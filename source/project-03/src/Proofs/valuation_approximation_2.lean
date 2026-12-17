module
public import Proofs.etale_lift_valuation_2
public import Proofs.etale_lift_valuation_3
public import Proofs.etale_lift_valuation
public import Proofs.prime_nondivisibility_etale
public import Proofs.homogeneous_replacement_factorization
public import Proofs.weighted_homogeneous_scaling_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
namespace etale_lift_valuation_closing
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem rename_is_weighted_homogeneous {ι k : Type} [Field k] (c : MvPolynomial ι k) :
    (rename (some : ι → Option ι) c).IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using isWeightedHomogeneous_C (fun o : Option ι => o.elim 1 fun _ => 0) a
  | add f g hf hg => simpa using hf.add hg
  | mul_X f i hf =>
    simpa using hf.mul (isWeightedHomogeneous_X k (fun o : Option ι => o.elim 1 fun _ => 0) (some i))

theorem main_result_internal (hA : valuation_subring_integrality_4) (left_kernel_of_one_minus_eps : standard_etale_lift_exists) (hR : prime_nondivisibility_under_rename_etale_lift_valuation_closing_3)
    (hB : existence_of_factorization_polynomial) (hH : weighted_homogeneous_preservation_etale_lift_valuation_closing_2) : etale_lift_valuation_closing := by
  intro hIJ prime_lift ι α β γ K _ _ _ _ s s' ρ b n w θ u v π ha hS p _ hp d m z i hz
  obtain ⟨c, hc0, hc⟩ := hS p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) d z hz
  refine ⟨c, hc0, fun j a => ?_⟩
  set G : MvPolynomial (Option ι) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
    (rename some c * (X (some (v j)) * X (some (θ a))) ^ p * X (some (u i)) ^ b * X none ^ (p + b)) ^ m with hG
  have h_poly_weight_bounded : G.IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) ((p + b) * m) := by
    have hX : ∀ l : ι, (X (some l) : MvPolynomial (Option ι) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).IsWeightedHomogeneous
        (fun o => o.elim 1 fun _ => 0) 0 := fun l => by
      simpa using isWeightedHomogeneous_X (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun o : Option ι => o.elim 1 fun _ => 0) (some l)
    have hT : (X none : MvPolynomial (Option ι) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).IsWeightedHomogeneous
        (fun o => o.elim 1 fun _ => 0) 1 := by
      simpa using isWeightedHomogeneous_X (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun o : Option ι => o.elim 1 fun _ => 0) none
    have h := (((((rename_is_weighted_homogeneous c).mul (((hX (v j)).mul (hX (θ a))).pow p)).mul
      ((hX (u i)).pow b)).mul (hT.pow (p + b))).pow m)
    convert h using 1
    simp [smul_eq_mul, mul_comm]
  obtain ⟨P, hP⟩ := hB prime_lift ι α β γ K s' ρ n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) G fun S _ _ O t y f hf => by
    have := hA hIJ left_kernel_of_one_minus_eps hR ι α β γ K s' ρ b n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) ha c hc S O t y f hf i j a
    simpa [G, aeval_rename, Function.comp_def] using pow_mem this m
  obtain ⟨P', h_prime_3, hP'⟩ := hH ι α β γ K s' ρ n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) G _ P h_poly_weight_bounded hP
  refine ⟨P', h_prime_3, fun S _ _ t y D hD hF => ?_⟩
  dsimp only
  rw [hP' S t y D hD hF]
  simp [G, aeval_rename, Function.comp_def]

end etale_lift_valuation_closing

public theorem valuation_approximation_unconditional : etale_lift_valuation_closing :=
  etale_lift_valuation_closing.main_result_internal etale_lift_valuation_closing.main_integral_closing_statement_etale_lift_valuation_closing_3 etale_lift_valuation_closing.is_etale_lift_valuation_closing
    etale_lift_valuation_closing.prime_nondivisibility_under_rename_etale_lift_valuation_closing_2 etale_lift_valuation_closing.main_factorization_polynomial_existence
    etale_lift_valuation_closing.weighted_homogeneous_preservation_etale_lift_valuation_closing_3

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
