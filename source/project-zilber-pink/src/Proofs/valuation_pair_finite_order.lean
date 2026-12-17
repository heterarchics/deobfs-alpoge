import Proofs.bounded_approximation_2
import Proofs.dirichlet_domain_bound

theorem fast_growing_bounds_algebraic.J.to_rat_alg_hom (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) {F : ℕ → ℕ} (h : irreducible_triple_structure.transfer_from_height_to_finiteness F) : approximation_data_main.valuation_pair_statement F := fun D R s => ⟨(h D R s).1, fun B b M m l p q =>
  let ⟨w, r, η, a, c, d, e⟩ := (h D R s).2 B b M m l p q
  ⟨w, r, η, a, c, ⟨d.1.2.2.2.1, fast_growing_bounds_algebraic.approximation_data_main.dirichlet_domain_bound lv d.1⟩, e⟩⟩
