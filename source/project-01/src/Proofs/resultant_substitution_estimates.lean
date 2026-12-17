import Proofs.matrix_poly_differential_ops

noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems.completion_lipschitz_norm_bounds
variable {s N d : ℕ} {A : Type} [CommRing A]
theorem symmetric_poly_homogeneous (G : Fin (s + 1) → exponential_map_posdef N A) (j : Fin (s + 1)) (u : exponential_map_posdef N A) : matrix_determinant_polynomial_ideal_saturation_main_theorems (Function.update G j u) =
    ((Matrix.of fun j l => rename (fun i => (l, i)) (G j) : Matrix _ _ (approximate_eigen_valuation s N A)).updateRow j fun l => rename (fun i => (l, i)) u).det := by
  refine congrArg Matrix.det (Matrix.ext fun j' l => ?_)
  by_cases e : j' = j
  · subst e
    simp
  · simp [Matrix.updateRow_ne e, Function.update_of_ne e]
theorem update_resultant_additivity (G : Fin (s + 1) → exponential_map_posdef N A) (j : Fin (s + 1)) (u : exponential_map_posdef N A) {v : exponential_map_posdef N A} (h : v ∈ Submodule.span A (Set.range G)) :
    ∃ c : A, matrix_determinant_polynomial_ideal_saturation_main_theorems (Function.update G j (u + v)) = matrix_determinant_polynomial_ideal_saturation_main_theorems (Function.update G j u) + C c * matrix_determinant_polynomial_ideal_saturation_main_theorems G := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 h
  refine ⟨c j, ?_⟩
  rw [symmetric_poly_homogeneous, symmetric_poly_homogeneous, matrix_determinant_polynomial_ideal_saturation_main_theorems, ← smul_eq_mul, ← Matrix.det_updateRow_sum _ j fun i => (C (c i) : approximate_eigen_valuation s N A), ← Matrix.det_updateRow_add]
  refine congrArg (fun r => (Matrix.updateRow _ j r).det) (funext fun l => ?_)
  simp [smul_eq_C_mul]
theorem substitution_preserves_homogeneity_resultant_substitution_properties (Y : Matrix (Fin N) (Fin N) A) {f : exponential_map_posdef N A} (h : f.IsHomogeneous d) (p : 0 < d) : (H_det_one Y f).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => by
    have := ((isHomogeneous_X A j).mul (h.pderiv (i := i))).C_mul (Y i j)
    rwa [Nat.add_sub_cancel' p] at this
theorem mulVec_add_2 (Y : Matrix (Fin N) (Fin N) A) (f g : exponential_map_posdef N A) : H_det_one Y (f + g) = H_det_one Y f + H_det_one Y g := by
  simp only [H_det_one, map_add, mul_add, Finset.sum_add_distrib]
theorem eval_pair_smul (Y : Matrix (Fin N) (Fin N) A) (a : A) (f : exponential_map_posdef N A) : H_det_one Y (a • f) = a • H_det_one Y f := by
  simp only [H_det_one, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]
theorem resultant_additive_in_matrix (Y Z : Matrix (Fin N) (Fin N) A) (a : A) (F : approximate_eigen_valuation s N A) : matrix_differential_operator_ideal_saturation_main_theorems (Y + a • Z) F = matrix_differential_operator_ideal_saturation_main_theorems Y F + C a * matrix_differential_operator_ideal_saturation_main_theorems Z F := by
  simp only [matrix_differential_operator_ideal_saturation_main_theorems, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem index_type_constructor (pointwise_subset_of_family_eq : subst_operational_identities) (st : saturation_axioms) (ms : polynomial_action_properties) (tb : d_operator_axioms) (pb : alternating_map_axioms) (inner_product_def : nonvanishing_det_condition) : trivial_square_zero_spec := by
  intro s N n d a b k E _ _ _ _ F D holds_commutation_under_algebra_map ⟨e, g, h1, h2, h3⟩
  obtain ⟨G, lift_upper_half_plane, hG⟩ := inner_product_def s N n d a b E F holds_commutation_under_algebra_map
  have commutator_N_d : ∀ (f : exponential_map_posdef N E) α, (extend_derivation_to_poly D f).coeff α = D (f.coeff α) := fun f => ((pointwise_subset_of_family_eq N E f).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨⟨ε, -, hε⟩, tb⟩ := tb s N d
  have hT := (tb E F holds_commutation_under_algebra_map.additive_map_vanishes_on_closure).1
  have h_eventually_homog : ∀ β, logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems D F) β = extend_derivation_to_poly D (logHeight_sum_bound d F β) := fun β => MvPolynomial.ext _ _ fun α => by
    rw [hε, commutator_N_d, hε, ((ms s N E F).2.2.2.2.2.2.2.2.2 k D).1]
  have : ∀ i, ∃ c : Fin N → E, ∀ l, g i l - X l ^ e * ∑ j, C (c j) * X j ∈ witt_ideal d F := fun i => by
    obtain ⟨f, p, q⟩ := holds_commutation_under_algebra_map.nice.2.2.1 e (g i) (h1 i) (h2 i)
    have p : f ∈ homogeneousSubmodule (Fin N) E 1 := p
    rw [homogeneousSubmodule_one_eq_span_X] at p
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 p
    exact ⟨c, by simpa only [smul_eq_C_mul, witt_ideal] using q⟩
  choose Y hY using this
  have m1 : ∀ β, extend_derivation_to_poly D (logHeight_sum_bound d F β) - H_det_one (.of Y) (logHeight_sum_bound d F β) ∈ Submodule.span E (Set.range G) := fun β => by
    refine (hG _).2 ⟨?_, (((pointwise_subset_of_family_eq N E _).2.2.2.2.2.2.2.2.2 k D).2.1 d (hT β)).sub (substitution_preserves_homogeneity_resultant_substitution_properties _ (hT β) holds_commutation_under_algebra_map.pos)⟩
    rw [witt_ideal, ← (st N E _).2.1]
    refine fun l => ⟨e, ?_⟩
    have p : ∑ i, pderiv i (logHeight_sum_bound d F β) * g i l - X l ^ e * logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems D F) β ∈ witt_ideal d F := h3 β l
    show _ ∈ witt_ideal d F
    convert (witt_ideal d F).sub_mem ((witt_ideal d F).sum_mem fun i (_ : i ∈ Finset.univ) => (witt_ideal d F).mul_mem_left (pderiv i (logHeight_sum_bound d F β)) (hY i l)) p using 1
    rw [h_eventually_homog]
    simp only [mul_sub, Finset.sum_sub_distrib, H_det_one, Finset.mul_sum, Matrix.of_apply, sub_sub_sub_cancel_left]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have hh : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
  obtain ⟨-, -, main_composite_result_height_bounds, primrec2_pair_fst, -, -, -, power_eight_le_two_pow, lower_bound_9⟩ := pb s N d E G hh
  rw [← lift_upper_half_plane] at main_composite_result_height_bounds primrec2_pair_fst power_eight_le_two_pow lower_bound_9
  have rho_inv_mul_eq_one : ∀ f ∈ Submodule.span E (Set.range (logHeight_sum_bound d F)), f ∈ Submodule.span E (Set.range G) ∧ extend_derivation_to_poly D f - H_det_one (.of Y) f ∈ Submodule.span E (Set.range G) := fun f m => by
    induction m using Submodule.span_induction with
    | mem x h => obtain ⟨β, rfl⟩ := h; exact ⟨main_composite_result_height_bounds β, m1 β⟩
    | zero => exact ⟨zero_mem _, by simp [extend_derivation_to_poly, H_det_one]⟩
    | add x y _ _ p q =>
      refine ⟨add_mem p.1 q.1, ?_⟩
      have : extend_derivation_to_poly D (x + y) = extend_derivation_to_poly D x + extend_derivation_to_poly D y := MvPolynomial.ext _ _ fun α => by simp [commutator_N_d]
      rw [this, mulVec_add_2, add_sub_add_comm]
      exact add_mem p.2 q.2
    | smul c x _ p =>
      refine ⟨Submodule.smul_mem _ c p.1, ?_⟩
      have : extend_derivation_to_poly D (c • x) = c • extend_derivation_to_poly D x + D c • x := MvPolynomial.ext _ _ fun α => by simp [commutator_N_d, mul_comm]
      rw [this, eval_pair_smul, add_sub_right_comm, ← smul_sub]
      exact add_mem (Submodule.smul_mem _ c p.2) (Submodule.smul_mem _ _ p.1)
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 holds_commutation_under_algebra_map.ne
  choose c hc using fun j => update_resultant_additivity G j (H_det_one (.of Y) (G j)) (rho_inv_mul_eq_one _ ((Submodule.smul_mem_iff _ hα).1 (primrec2_pair_fst α j))).2
  refine ⟨.of Y + ((∑ j, c j) / (((s + 1) * d : ℕ) : E)) • 1, ?_⟩
  rw [resultant_additive_in_matrix, ((ms s N E F).2.2.2.1 d holds_commutation_under_algebra_map.additive_map_vanishes_on_closure).2.2.1, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_pos s.succ_pos holds_commutation_under_algebra_map.pos).ne'), power_eight_le_two_pow, lower_bound_9, map_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lift_upper_half_plane, ← hc, add_sub_cancel]
end ideal_saturation_main_theorems.completion_lipschitz_norm_bounds
