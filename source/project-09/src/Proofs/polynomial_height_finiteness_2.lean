module
public import Proofs.alg_hom_nonvanishing
public import Proofs.diophantine_height_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem under_conditions_polynomial_height_finiteness (hF : existence_of_type_and_map) (G : ℕ → ℕ) (h : counting_bound_product_form G) :
    height_bound_conjecture_diophantine_approximation_height_bounds := by
  intro P m f _ nonvanishing_log_representation hind
  obtain ⟨g, T, hb, hfr⟩ := hF P m 0 (P.n + 1) f nonvanishing_log_representation
  obtain ⟨U, _, hU⟩ := pair_nonvanishing_and_avoidance P f T hb.1.2.1 (G g) (q := 1) one_ne_zero
  refine ⟨U, (G g : ℝ), fun d => ⟨(G (g + d) : ℝ), ?_⟩⟩
  intro F _ _ hd φ
  subst hd
  rcases h g P T m f hb hfr hind F _ (pair_extension_preserves_property P U φ) with hex | hle
  · exact absurd hex (hU F φ).2
  · exact hle

end bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness
