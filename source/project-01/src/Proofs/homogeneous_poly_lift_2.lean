import Proofs.derivation_height_bounds
set_option autoImplicit false

noncomputable section
namespace ideal_saturation_main_theorems.D.ideal_dimension_formula
open MvPolynomial Matrix derivation_frame_existence ideal_saturation_main_theorems.B
variable {K A B : Type} [Field K] [CommRing A] [CommRing B] {N q c d s : ℕ}

theorem vanishing_on_invertible_R_matrices [CharZero K] (O : ValuationSubring K) (t : (2 : K)⁻¹ ∈ O) {g : Matrix (Fin N) (Fin N) ℚ}
    (h : ∃ g', g * g' = 1 ∧ ∀ i j, g i j ∈ Subring.closure {(2 : ℚ)⁻¹} ∧ g' i j ∈ Subring.closure {(2 : ℚ)⁻¹}) : ∃ u : GL (Fin N) O, ∀ i j, (u.val i j : K) = g i j := by
  obtain ⟨g', e, h⟩ := h
  have m : ∀ x ∈ Subring.closure {(2 : ℚ)⁻¹}, (x : K) ∈ O := (Subring.closure_le (t := O.toSubring.comap (Rat.castHom K))).2 (by
    rintro _ rfl
    simpa using t)
  have k : (Matrix.of fun i j => (⟨g i j, m _ (h i j).1⟩ : O)) * (Matrix.of fun i j => (⟨g' i j, m _ (h i j).2⟩ : O)) = 1 := Matrix.map_injective O.subtype_injective
    (((map_mul O.subtype.mapMatrix _ _).trans ((map_mul (Rat.castHom K).mapMatrix g g').symm.trans (by rw [e, map_one]))).trans (map_one O.subtype.mapMatrix).symm)
  exact ⟨⟨_, _, k, mul_eq_one_comm.1 k⟩, fun _ _ => rfl⟩
theorem det_nonzero_adjoin (v : GL (Fin q) A) (H : Fin q → exponential_map_posdef N A) : gen (fun j => ∑ j', C (v.val j j') * H j') = gen H := by
  have l : ∀ (M : Matrix (Fin q) (Fin q) (exponential_map_posdef N A)) H, gen (M *ᵥ H) ≤ gen H := fun M H => Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact (gen H).sum_mem (t := Finset.univ) fun i _ => (gen H).mul_mem_left (M j i) (Ideal.subset_span (s := Set.range H) ⟨i, rfl⟩))
  refine (l (v.val.map C) H).antisymm (le_of_eq_of_le ?_ (l ((v⁻¹).val.map C) (v.val.map C *ᵥ H)))
  rw [mulVec_mulVec, ← Matrix.map_mul, v.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
theorem sigma_fst_is_type_fn (pointwise_subset_of_family_eq : subst_operational_identities) (f : A →+* B) (g : Matrix (Fin N) (Fin N) A) (v : Fin q → A) (G : Fin q → exponential_map_posdef N A) :
    map f (∑ j, C (v j) * subst g (G j)) = ∑ j, C (f (v j)) * subst (g.map f) (map f (G j)) := by
  simp only [map_sum, map_mul, map_C, ((pointwise_subset_of_family_eq N A _).2.2.2.2.2.1 B f).1]
theorem map_subst_x (f : A →+* B) (x : bounded_multi_indices N d → A) : map f (degree_bounded_polynomial x) = degree_bounded_polynomial fun α => f (x α) := (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)
theorem eval_tuple (x : bounded_multi_indices N d → A) (β : Fin N →₀ ℕ) : (degree_bounded_polynomial x).coeff β = if h : β ∈ bounded_multi_indices N d then x ⟨β, h⟩ else 0 := by
  rw [degree_bounded_polynomial, coeff_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨β, h⟩ : bounded_multi_indices N d) (fun α _ n => by rw [coeff_monomial, if_neg fun e => n (Subtype.ext e)]) (by simp), coeff_monomial, if_pos rfl]
  · exact Finset.sum_eq_zero fun α _ => by rw [coeff_monomial, if_neg fun e : α.1 = β => h (e ▸ α.2)]
theorem bound_sum_involving_T6 {β : Fin N →₀ ℕ} : β ∈ bounded_multi_indices N d ↔ β.degree = d := by simp [bounded_multi_indices, Finsupp.degree_eq_sum]
theorem hom (x : bounded_multi_indices N d → A) : (degree_bounded_polynomial x).IsHomogeneous d := .sum _ _ _ fun α _ => isHomogeneous_monomial _ (bound_sum_involving_T6.1 α.2)
theorem G_composition {F : exponential_map_posdef N A} (h : F.IsHomogeneous d) : degree_bounded_polynomial (fun α : bounded_multi_indices N d => F.coeff α.1) = F := MvPolynomial.ext _ _ fun β => by
  rw [eval_tuple]
  split_ifs with k
  exacts [rfl, (h.coeff_eq_zero (mt bound_sum_involving_T6.2 k)).symm]

def build_matrix_substituted_poly (z : (Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × bounded_multi_indices N d → A) (j : Fin q) : exponential_map_posdef N A :=
  ∑ j', C (z (.inl (.inr (j, j')))) * subst (Matrix.of fun k k' => z (.inl (.inl (k, k')))) (degree_bounded_polynomial fun α => z (.inr (j', α)))
attribute [local irreducible] bounded_multi_indices degree_bounded_polynomial subst in
theorem universal_parametrization_main (pointwise_subset_of_family_eq : subst_operational_identities) (sum_is_type_fn : gl_action_preserves_conditions) (lower_half_digit : gl_action_axioms) (b_prime_decomposition : axiom_structure_exists) (N c d q : ℕ) (U : Fin q → exponential_map_posdef N (MvPolynomial (Fin q × bounded_multi_indices N d) ℚ)) (hU : ∀ j, U j = degree_bounded_polynomial fun α => X (j, α)) :
    ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (Fin q × bounded_multi_indices N d) ℚ) (a : Fin q × bounded_multi_indices N d → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × bounded_multi_indices N d) ℚ) (e : Fin N × Fin N ⊕ Fin q × Fin q → ℚ),
      ∀ (K : Type) [Field K] [CharZero K], (∀ G : Fin q → exponential_map_posdef N K, (∀ j, (G j).IsHomogeneous d) → ∃ y, ef U y = G) ∧ ∀ y : _ → K, (fun i => aeval (Sum.elim (Rat.cast ∘ e) y) (a i)) = y ∧
        (∀ O : ValuationSubring K, ((∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) ↔ exists_lift_with_bounded_coeff c O (ef U y)) ∧ ∀ γ, (∀ j, ef U (fun i => aeval (Sum.elim γ y) (a i)) j =
          ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (ef U y j')) ∧ ∀ (O : ValuationSubring K) (u : GL (Fin N) O) (v : GL (Fin q) O),
            (∀ i j, (u.val i j : K) = γ (.inl (i, j))) → (∀ i j, (v.val i j : K) = γ (.inr (i, j))) → exists_lift_with_bounded_coeff c O (ef U y) → exists_lift_with_bounded_coeff c O (ef U fun i => aeval (Sum.elim γ y) (a i)) := by
  obtain ⟨E⟩ := b_prime_decomposition N c d (Fin q)
  obtain ⟨F, hF⟩ : ∃ F : Fin q → exponential_map_posdef N (MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × bounded_multi_indices N d) ℚ), ∀ j, F j = build_matrix_substituted_poly X j := ⟨_, fun _ => rfl⟩
  simp only [build_matrix_substituted_poly] at hF
  refine ⟨E.t, fun l => eval_coeff_hom_ambient_hypotheses_valuation_transfer U (E.φ l), fun i => (F i.1).coeff i.2.1, Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun k => if k.1 = k.2 then 1 else 0, fun K _ _ => ?_⟩
  have f : ∀ (y : _ → K) j, ef U y j = degree_bounded_polynomial fun α => y (j, α) := fun y j => by
    rw [ef, span_2, hU, map_subst_x]; exact congrArg degree_bounded_polynomial (funext fun α => aeval_X (R := ℚ) y (j, α))
  have m : ∀ (y : _ → K) γ j, ef U (fun i : Fin q × bounded_multi_indices N d => aeval (Sum.elim γ y) ((F i.1).coeff i.2.1)) j =
      ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (ef U y j') := fun y γ j => by
    rw [f]
    refine (map_subst_x (aeval (Sum.elim γ y) : _ →ₐ[ℚ] K).toRingHom fun α : bounded_multi_indices N d => (F j).coeff α.1).symm.trans ?_
    rw [G_composition (by rw [hF]; exact .sum _ _ _ fun j' _ => ((pointwise_subset_of_family_eq N _ _).2.2.1 _ d (hom _)).C_mul _), hF, sigma_fst_is_type_fn pointwise_subset_of_family_eq]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [f, map_subst_x]
    congr 2
    exacts [aeval_X (R := ℚ) _ _, Matrix.ext fun _ _ => aeval_X (R := ℚ) _ _, congrArg degree_bounded_polynomial (funext fun α => aeval_X (R := ℚ) (Sum.elim γ y) (.inr (j', α)))]
  refine ⟨fun G h => ⟨fun i => (G i.1).coeff i.2.1, funext fun j => (f _ j).trans (G_composition (h j))⟩, fun y => ⟨funext fun i => ?_, fun O => ?_, fun γ => ⟨m y γ, ?_⟩⟩⟩
  · have k := congrArg (·.coeff i.2.1) (m y (Rat.cast ∘ Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun k => if k.1 = k.2 then 1 else 0) i.1)
    rw [show (Matrix.of fun k k' => ((Rat.cast : ℚ → K) ∘ Sum.elim (fun k : Fin N × Fin N => if k.1 = k.2 then 1 else 0) fun k : Fin q × Fin q => if k.1 = k.2 then 1 else 0) (.inl (k, k'))) = 1 from
      Matrix.ext fun k k' => by simp [one_apply, apply_ite (Rat.cast : ℚ → K)], Finset.sum_eq_single i.1 (fun j _ n => by simp [n.symm]) (by simp), (pointwise_subset_of_family_eq N K _).1, f, f] at k
    simpa [eval_tuple] using k
  · rw [E.good K O _ fun j => f y j ▸ hom _]
    refine and_congr ⟨fun h j α => ?_, fun h i => by simpa [f, eval_tuple] using h i.1 i.2.1⟩ (exists_congr fun l => Eq.congr_left (congrArg O.valuation (RingHom.congr_fun
      (show (aeval y : _ →ₐ[ℚ] K).toRingHom.comp (eval_coeff_hom_ambient_hypotheses_valuation_transfer U) = eval_coeff_hom_ambient_hypotheses_valuation_transfer (ef U y) from ringHom_ext (fun r => by simp) fun i => by simp [eval_coeff_hom_ambient_hypotheses_valuation_transfer, span_2, coeff_map]) (E.φ l))))
    rw [f, eval_tuple]
    split_ifs
    exacts [h _, O.zero_mem]
  · rintro O u v hu ratio_le_sum_cross ⟨G, e, r⟩
    refine ⟨fun j => ∑ j', C (v.val j j') * subst u.val (G j'), funext fun j => ?_, (sum_is_type_fn N c O _ _ G _ u ((det_nonzero_adjoin v _).trans ((lower_half_digit N O ⊥ u).2.2.2.2.1 _ G))).1 r⟩
    rw [m, ← e, span_2, sigma_fst_is_type_fn pointwise_subset_of_family_eq]
    exact Finset.sum_congr rfl fun j' _ => by rw [← ratio_le_sum_cross, show (Matrix.of fun i i' => γ (.inl (i, i'))) = u.val.map O.subtype from Matrix.ext fun i i' => (hu i i').symm]; rfl

theorem scale_gl_by_unit (tb : d_operator_axioms) (sum_is_type_fn : gl_action_preserves_conditions) (lower_half_digit : gl_action_axioms) (O : ValuationSubring K) {a : O} (u : IsUnit a) {F : approximate_eigen_valuation s N K} (h : ideal_saturation_main_theorems.ramification_condition_ramification_uniformization c d O F) : ideal_saturation_main_theorems.ramification_condition_ramification_uniformization c d O (C (a : K) * F) := by
  obtain ⟨F, rfl, r, I, k⟩ := h
  obtain ⟨⟨e, -, t⟩, -⟩ := tb s N d
  have p : ∀ β, logHeight_sum_bound d (C a * F) β = C a * logHeight_sum_bound d F β := fun β => MvPolynomial.ext _ _ fun α => by rw [t, coeff_C_mul, coeff_C_mul, t]
  refine ⟨C a * F, by rw [map_mul, map_C]; rfl, (sum_is_type_fn N c O _ _ _ _ 1 (Eq.trans (le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)) (lower_half_digit N O _ 1).1.symm)).1 r, I, ?_⟩
  · rintro _ ⟨β, rfl⟩
    exact p β ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨β, rfl⟩)
  · rintro _ ⟨β, rfl⟩
    exact (Ideal.unit_mul_mem_iff_mem _ (u.map C)).1 (Ideal.subset_span ⟨β, p β⟩)
  · rw [show jacobian_coefficient_matrix I (C a * F) = a • jacobian_coefficient_matrix I F from Matrix.ext fun x y => by
      simp only [jacobian_coefficient_matrix, of_apply, Matrix.smul_apply, pderiv_C_mul, mul_left_comm _ (C a), ← Finset.mul_sum, coeff_C_mul, smul_eq_mul], det_smul]
    exact (u.pow _).mul k

theorem coeff_lift_surjective (f : A →+* B) (x : column_degree_d_exponent_finset s N d → A) : map f (reconstruct_from_coefficients_ideal_saturation_main_theorems x) = reconstruct_from_coefficients_ideal_saturation_main_theorems fun α => f (x α) := (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)
def block_determinant_construction (z : (Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ column_degree_d_exponent_finset s N d → A) : approximate_eigen_valuation s N A :=
  C (z (.inl (.inr (0, 0)))) * matrix_substitution_polynomial (Matrix.of fun i j => z (.inl (.inl (i, j)))) (reconstruct_from_coefficients_ideal_saturation_main_theorems fun α => z (.inr α))
attribute [local irreducible] column_degree_d_exponent_finset reconstruct_from_coefficients_ideal_saturation_main_theorems matrix_substitution_polynomial
theorem fiber_action_on_point (ms : polynomial_action_properties) (tb : d_operator_axioms) (sum_is_type_fn : gl_action_preserves_conditions) (lower_half_digit : gl_action_axioms) (gl_integral_lift : valuation_GL_invariance) (s N c d : ℕ) :
    ∃ (a : column_degree_d_exponent_finset s N d → MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ column_degree_d_exponent_finset s N d) ℚ) (e : Fin N × Fin N ⊕ Fin 1 × Fin 1 → ℚ), ∀ (K : Type) [Field K] [CharZero K] (y : column_degree_d_exponent_finset s N d → K),
      (fun i => aeval (Sum.elim (Rat.cast ∘ e) y) (a i)) = y ∧ ∀ γ, reconstruct_from_coefficients_ideal_saturation_main_theorems (fun i => aeval (Sum.elim γ y) (a i)) = C (γ (.inr (0, 0))) * matrix_substitution_polynomial (Matrix.of fun i j => γ (.inl (i, j))) (reconstruct_from_coefficients_ideal_saturation_main_theorems y) ∧
        ∀ (O : ValuationSubring K) (u : GL (Fin N) O) (v : GL (Fin 1) O), (∀ i j, (u.val i j : K) = γ (.inl (i, j))) → (∀ i j, (v.val i j : K) = γ (.inr (i, j))) →
          ideal_saturation_main_theorems.ramification_condition_ramification_uniformization c d O (reconstruct_from_coefficients_ideal_saturation_main_theorems y) → ideal_saturation_main_theorems.ramification_condition_ramification_uniformization c d O (reconstruct_from_coefficients_ideal_saturation_main_theorems fun i => aeval (Sum.elim γ y) (a i)) := by
  obtain ⟨F, hF⟩ : ∃ F : approximate_eigen_valuation s N (MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ column_degree_d_exponent_finset s N d) ℚ), F = block_determinant_construction X := ⟨_, rfl⟩
  rw [block_determinant_construction] at hF
  have mu : support_bounded_by_degree_ideal_saturation_main_theorems d F := fun α k => by
    rw [mem_support_iff, hF, coeff_C_mul] at k
    exact ((ms s N _ _).2.2.2.1 d ((ms s N _ 0).2.2.2.2.1 d _).1).1 _ (mem_support_iff.2 (right_ne_zero_of_mul k))
  refine ⟨fun i => F.coeff i.1, Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun _ => 1, fun K _ _ y => ?_⟩
  have m : ∀ γ, reconstruct_from_coefficients_ideal_saturation_main_theorems (fun i : column_degree_d_exponent_finset s N d => aeval (Sum.elim γ y) (F.coeff i.1)) = C (γ (.inr (0, 0))) * matrix_substitution_polynomial (Matrix.of fun i j => γ (.inl (i, j))) (reconstruct_from_coefficients_ideal_saturation_main_theorems y) := fun γ => by
    refine (coeff_lift_surjective (aeval (Sum.elim γ y) : _ →ₐ[ℚ] K).toRingHom fun i : column_degree_d_exponent_finset s N d => F.coeff i.1).symm.trans ?_
    rw [((ms s N _ F).2.2.2.1 d mu).2.2.2, hF, map_mul, map_C, ((ms s N _ _).2.2.2.2.2.1 K _).1, coeff_lift_surjective]
    congr 2
    exacts [aeval_X (R := ℚ) _ _, Matrix.ext fun _ _ => aeval_X (R := ℚ) _ _, congrArg reconstruct_from_coefficients_ideal_saturation_main_theorems (funext fun α => aeval_X (R := ℚ) (Sum.elim γ y) (.inr α))]
  refine ⟨funext fun i => ?_, fun γ => ⟨m γ, fun O u v hu ratio_le_sum_cross h => ?_⟩⟩
  · have k := congrArg (·.coeff i.1) (m (Rat.cast ∘ Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun _ => 1))
    rw [show (Matrix.of fun k k' => ((Rat.cast : ℚ → K) ∘ Sum.elim (fun k : Fin N × Fin N => if k.1 = k.2 then 1 else 0) fun _ : Fin 1 × Fin 1 => 1) (.inl (k, k'))) = 1 from
      Matrix.ext fun k k' => by simp [one_apply, apply_ite (Rat.cast : ℚ → K)], (ms s N K _).1] at k
    simpa [((ms s N K 0).2.2.2.2.1 d _).2] using k
  · rw [m, ← ratio_le_sum_cross, show (Matrix.of fun i i' => γ (.inl (i, i'))) = (Matrix.GeneralLinearGroup.map O.subtype u).val from Matrix.ext fun i i' => (hu i i').symm]
    exact scale_gl_by_unit tb sum_is_type_fn lower_half_digit O (by simpa using (Matrix.isUnit_iff_isUnit_det _).1 v.isUnit) (gl_integral_lift s N c d K O _ _ ((ms s N K 0).2.2.2.2.1 d y).1 (fun i j => ⟨(u.val i j).2, ((u⁻¹).val i j).2⟩) h)
end ideal_saturation_main_theorems.D.ideal_dimension_formula
