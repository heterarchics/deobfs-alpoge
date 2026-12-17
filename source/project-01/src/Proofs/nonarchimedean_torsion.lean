import Proofs.abelian_variety_heights
import Proofs.bilinear_pair_valuation_bounds
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.adjoin_separable : theta_abelian_variety_heights.polynomial_root_separation_bound_number_theoretic_transfer := fun _ _ _ _ _ L _ _ _ _ c nonarchimedean_valuation_sum_bound g inv_fun_decode hn cg =>
  theta_abelian_variety_heights.P.separates_points_by_algebra_maps.from_avg nonarchimedean_valuation_sum_bound (L := L) c.ne (fun a b => (c.add a b).imp fun _ h q => congrFun h.2 q) g.1 g.2 inv_fun_decode hn cg
