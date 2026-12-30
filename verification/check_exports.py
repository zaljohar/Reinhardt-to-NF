"""Inspect kernel-export expressions independently of the project inventory."""

from pathlib import Path

import sys, json
from graphlib import TopologicalSorter

if not __debug__:
    raise RuntimeError("Run the dependency audit without Python optimization")


def check(path):
    names = {0: ""}
    expr = []
    defs = {}
    kinds = {}
    canon = {}
    # An inductive family and its constructors/recursors are one kernel block.
    for line in path.open():
        row = json.loads(line)
        if "in" in row:
            s = row.get("str") or row["num"]
            n = names[s["pre"]]
            names[row["in"]] = (n + "." if n else "") + str(s.get("str", s.get("i")))
        elif "ie" in row:
            assert row.pop("ie") == len(expr)
            [(k, d)] = row.items()
            if k == "const":
                e = (names[d["name"]],)
            elif k == "proj":
                e = (names[d["typeName"]], d["struct"])
            elif k == "app":
                e = (d["fn"], d["arg"])
            elif k in ["forallE", "lam"]:
                e = (d["type"], d["body"])
            elif k == "letE":
                e = (d["type"], d["value"], d["body"])
            elif k in ["sort", "bvar", "natVal", "strVal", "lit"]:
                e = ()
            else:
                raise ValueError(row)
            assert all(type(i) == str or 0 <= i < len(expr) for i in e)
            expr.append(e)
        elif "il" not in row and "meta" not in row:
            [(kind, d)] = row.items()
            assert kind in ["def", "thm", "opaque", "axiom", "quot", "inductive"]
            group = d["types"] + d["ctors"] + d["recs"] if kind == "inductive" else [d]
            key = names[group[0]["name"]]
            stack = []
            for part in group:
                n = names[part["name"]]
                assert n not in canon, n
                canon[n] = key
                kinds[n] = kind
                assert not part.get("isUnsafe") and part.get("safety", "safe") == "safe", n
                stack.append(part["type"])
                if "value" in part:
                    stack.append(part["value"])
                for r in part.get("rules", []):
                    stack.append(r["rhs"])
            seen = set()
            deps = set()
            while stack:
                i = stack.pop()
                if isinstance(i, str):
                    deps.add(i)
                elif i not in seen:
                    seen.add(i)
                    stack.extend(expr[i])
            defs[key] = deps
    for k, v in defs.items():
        defs[k] = {canon[n] for n in v}
        if kinds[k] == "inductive":
            defs[k].discard(k)
    order = list(TopologicalSorter(defs).static_order())

    def closure(start):
        result = set()
        q = [canon[start]]
        while q:
            n = q.pop()
            if n not in result:
                result.add(n)
                q.extend(defs[n])
        return result

    print(path.name, len(canon), "names,", len(order), "acyclic blocks")
    print("Axioms:", sorted(k for k in canon if kinds[k] == "axiom"))
    assert {k for k in canon if kinds[k] == "axiom"} == {
        "propext",
        "Classical.choice",
        "Quot.sound",
    }
    for k in [
        "Transfer.ZFR",
        "Transfer.NF",
        "Ground.Consistent",
        "Ground.soundness",
        "Ground.completeness",
        "ZR.nf_direct",
        "Transfer.conNF_of_conZFR",
        "Transfer.finite_contradiction_transfer",
    ]:
        c = closure(k)
        print(
            k,
            len(c),
            "blocks. Direct project dependencies:",
            sorted(
                n
                for n in defs[k]
                if n.startswith(("ZR.", "NFdef.", "Ground.", "Tableau.", "Transfer."))
            ),
        )
        assert not any(
            n.startswith(("Review.", "Frozen.", "Plain.", "CrossNF.", "Stress.")) for n in c
        )
        # Only the construction itself may use the passage from levels to NF.
        if k.startswith("Ground.") or k in ["Transfer.ZFR", "Transfer.NF"]:
            assert not any(n.startswith("RNF.") for n in c)
        if k in [
            "Transfer.ZFR",
            "Transfer.NF",
            "Ground.Consistent",
            "Ground.soundness",
            "Ground.completeness",
            "ZR.nf_direct",
        ]:
            assert not any(kinds[n] == "thm" and n.startswith("Transfer.") for n in c)
        if k.startswith("Ground."):
            assert not any(n.startswith(("ZR.", "NFdef.", "Transfer.")) for n in c)
        if k == "Transfer.ZFR":
            assert not any(
                n.startswith(
                    ("NFdef.", "Ground.", "Tableau.", "Transfer.NF", "Transfer.nf", "ZR.nf")
                )
                for n in c
            )
        if k == "Transfer.NF":
            assert not any(
                n.startswith(("Transfer.ZFR", "ZR.ZFR", "Ground.", "Tableau.", "ZR.nf")) for n in c
            )
        if k == "ZR.nf_direct":
            assert not any(
                n.startswith(("Ground.", "Tableau.", "Transfer.", "ZR.zfsetZF")) for n in c
            )
    c = closure("Transfer.conNF_of_conZFR")
    for n in [
        "Ground.completeness",
        "Ground.soundness",
        "Ground.termModel",
        "Tableau.saturate",
        "Tableau.sound",
        "Transfer.sourceModel",
        "ZR.nf_direct",
        "Transfer.target_iff",
        "ZR.step1",
        "ZR.crit",
        "ZR.homog",
        "ZR.E1_inj",
        "ZR.E2_onto",
        "ZR.PP_all",
        "ZR.lv_ext",
        "ZR.lv_comp",
        "ZR.Jl_elem",
        "RNF.limit",
        "RNF.nf_of_elem",
    ]:
        assert n in c, n
    # This branch must not contain the other route, even as unused material.
    for n in [
        "ZR.LS.At",
        "ZR.Fm.at",
        "ZR.ZFA",
        "ZR.M",
        "ZR.M_ZFA",
        "ZR.Lim",
        "ZR.shiftM",
        "ZR.nf_of_zfa",
        "ZR.nf_of_zfr",
        "ZR.zfa_with_shift",
        "RNF.nf_from_shift",
    ]:
        assert n not in canon, n
    assert not any(n.startswith("ZR.Lim.") for n in canon)
    assert "Ground.finite_support" in closure("Transfer.finite_contradiction_transfer")
    if path.name == "safe.ndjson":
        safe = (path.parent / "safe.txt").read_text().splitlines()
        assert len(set(safe)) == len(safe) and set(safe) <= set(canon), set(safe) - set(canon)
        print(len(safe), "safe project names present")
    selected = (path.parent / "roots.txt").read_text().splitlines()
    assert len(set(selected)) == len(selected) == 52
    for name in sorted(selected):
        assert kinds[name] == "thm", name
        print("ROOT", name)
    print("Dependency checks passed")
    return {k: defs[k] for k in c}


AUDITS = [
    ("language", "Review.language Transfer.tr_ok Transfer.nf_ok Stress.all_targets"),
    (
        "axioms",
        "Review.axiom_fidelity Transfer.source_iff Plain.sentences Stress.expanded_impossible",
    ),
    (
        "schemes",
        "Review.schemes Transfer.target_iff CrossNF.sentences CrossNF.shadow_test Stress.universal Stress.diagonal Stress.no_alias",
    ),
    ("embedding", "Review.single_embedding Stress.not_onto ZR.step1 ZR.Jl_elem"),
    ("recursion", "Review.recursion ZR.om_ind ZR.step1 ZR.j_nat"),
    ("dependencies", "Review.dependencies ZR.nf_direct"),
    (
        "syntactic",
        "Review.syntactic Transfer.conNF_of_conZFR Transfer.finite_contradiction_transfer Stress.crossed Review.rejectFalse",
    ),
]


def audit(root):
    trusted = Path(__file__).resolve().parent
    for name in ("safe.txt", "roots.txt"):
        if (root / name).read_bytes() != (trusted / name).read_bytes():
            raise ValueError("Untrusted inventory: " + name)
    assert check(root / "endpoints.ndjson") == check(root / "safe.ndjson")
    print("Main dependency graphs agree")
    selected = set((root / "roots.txt").read_text().splitlines())
    for i, (name, group) in enumerate(AUDITS, 1):
        assert set(group.split()) <= selected
        print(f"Audit {i} {name}: {group}")


if __name__ == "__main__":
    audit(Path(sys.argv[1]) if len(sys.argv) > 1 else Path.cwd())
