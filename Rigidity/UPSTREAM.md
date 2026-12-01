# Rigidity joint-density proof source

These files reproduce the transitive local source imports of `Rigidity.Flow.JointDensity` byte for byte from Jun Yin's `Lean-Rigidity_arXiv-1007.4652` at `bc7cca1390a9e92d199f987942aa04fe6a7bd3e4`. This directory retains the upstream namespace, module structure and Apache License 2.0. [Upstream source](https://github.com/JYin80/Lean-Rigidity_arXiv-1007.4652/tree/bc7cca1390a9e92d199f987942aa04fe6a7bd3e4)

The selected module proves `Rigidity.gbeLaw_eq_muStar` for the normalized Gaussian β-ensemble. Its local closure consists of the 15 Lean files in this directory. The external import is Mathlib. The unchanged sources were checked with Lean v4.36.0 and canonical Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The joint-density theorem and the Gaussian ensemble law it uses have axiom footprints `propext`, `Classical.choice` and `Quot.sound`.
