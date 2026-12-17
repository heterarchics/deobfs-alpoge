import Proofs.diophantine_axiom_framework
import Proofs.bounded_growth_bilinear
import Proofs.universal_localization_bounds
set_option autoImplicit false

open MvPolynomial derivation_frame_existence
namespace ideal_saturation_main_theorems
open integral_closure_localization_bounds

theorem integral_closure_localization_bounds.coeff_lift_surjective {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : column_degree_d_exponent_finset s N d → A) (y : column_degree_d_exponent_finset s N d → B) (h : ∀ i, f (x i) = y i) :
    map f (reconstruct_from_coefficients_ideal_saturation_main_theorems x) = reconstruct_from_coefficients_ideal_saturation_main_theorems y := by
  unfold reconstruct_from_coefficients_ideal_saturation_main_theorems
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, h]

theorem integral_closure_localization_bounds.prod_type_decidable (k : d_operator_axioms) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : column_degree_d_exponent_finset s N d → A) (y : column_degree_d_exponent_finset s N d → B)
    (h : ∀ i, f (x i) = y i) : span_2 f (logHeight_sum_bound d (reconstruct_from_coefficients_ideal_saturation_main_theorems x)) = logHeight_sum_bound d (reconstruct_from_coefficients_ideal_saturation_main_theorems y) := by
  obtain ⟨e, -, he⟩ := (k s N d).1
  funext β
  refine MvPolynomial.ext _ _ fun α => ?_
  unfold span_2
  rw [coeff_map, he, he, ← coeff_lift_surjective f x y h, coeff_map]

theorem witt_vector_implication_chain : diophantine_full_statement_extends_hypotheses → derivation_frame_existence.valuation_theoretic_facts → fraction_ring_transfer → generated_ideal_good_prime_chain → uniform_boundedness_principle → chain_and_tails_property := by
  intro k interleave_sequences_arithmetical_definability gg equiv_fin_to_finsupp st s N n d a b r
  obtain ⟨c, hc⟩ := st (column_degree_d_exponent_finset s N d) (fun c L _ _ y => ∀ H : ℝ, Module.finrank ℚ L ≤ r → 1 ≤ H → good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems y) → (∀ α, bounded_growth_embeddings H (y α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, O.valuation (D : L) = 1 → normalized_with_good_ideal n d a b O (reconstruct_from_coefficients_ideal_saturation_main_theorems y))
    (fun c c' l L _ _ y h H h1 h2 h3 h4 => (h H h1 h2 h3 h4).imp fun D p => ⟨p.1, p.2.1.trans (mono h2 l l), p.2.2⟩) fun K _ _ x hx => by
      obtain ⟨A₀, _, _, _, _, _, π, coeff_map_sum, p1, p2⟩ := lift_to_extended_index x hx
      have ne : ∀ P, π P ≠ 0 → aeval x (map (algebraMap ℤ ℚ) P) ≠ 0 := fun P h => by
        rw [aeval_map_algebraMap, ← p1]
        exact (map_ne_zero_iff _ (IsFractionRing.injective A₀ K)).2 h
      have rel : ∀ (L : Type) [Field L] [NumberField L] (y : column_degree_d_exponent_finset s N d → L), (∀ P : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ, aeval x P = 0 → aeval y P = 0) →
          ∀ P : MvPolynomial (column_degree_d_exponent_finset s N d) ℤ, aeval x P = 0 → aeval y P = 0 := fun L _ _ y h P e =>
        (aeval_map_algebraMap ℚ y P).symm.trans (h _ ((aeval_map_algebraMap ℚ x P).trans e))
      have x0 : ∀ i, algebraMap A₀ K (π (X i)) = x i := fun i => (p1 _).trans (aeval_X _ _)
      by_cases g : good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems x)
      swap
      · obtain ⟨u, u0, hu⟩ := gg s N n d a b A₀ K (reconstruct_from_coefficients_ideal_saturation_main_theorems fun i : column_degree_d_exponent_finset s N d => π (X i)) ((k.matrix_substitution_polynomial s N A₀ 0).2.2.2.2.1 d _).1
        obtain ⟨P, rfl⟩ := coeff_map_sum u
        refine ⟨_, 0, ne P u0, fun L _ _ y h1 h2 H _ _ h3 _ => (g ?_).elim⟩
        obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
        rw [aeval_map_algebraMap, ← hφ] at h2
        rw [← coeff_lift_surjective φ (fun i => π (X i)) y fun i => (hφ _).trans (aeval_X _ _)] at h3
        rw [← coeff_lift_surjective _ _ x x0]
        exact hu L φ h2 h3
      obtain ⟨T₁, f₁, t₁⟩ := k.prop_finite_descent N n d a b K _ _ g.nice.1
      obtain ⟨T₂, f₂, t₂⟩ := k.finite_descent_prop N K _ _ g.nice.2.1
      obtain ⟨α₀, a0⟩ : ∃ α, x α ≠ 0 := by_contra fun h => g.ne (Finset.sum_eq_zero fun α _ => by
        rw [not_not.1 fun e => h ⟨α, e⟩, monomial_zero])
      obtain ⟨u, u0, A, _, j, e, e1, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map⟩ := implies_loc A₀ (insert (x α₀)⁻¹ (T₁ ∪ T₂)) ((f₁.union f₂).insert _)
      obtain ⟨P, rfl⟩ := coeff_map_sum u
      have x1 : ∀ i, e (j (π (X i))) = x i := fun i => (phi_preserves_sum_condition _).trans (x0 i)
      have fa := t₁ A e _ e1 (fun t m => e2 (Or.inr (Or.inl m))) (prod_type_decidable k.logHeight_sum_bound e _ x x1)
      have sp := t₂ A e _ e1 (fun t m => e2 (Or.inr (Or.inr m))) (prod_type_decidable k.logHeight_sum_bound e _ x x1)
      obtain ⟨v, ratio_le_sum_cross⟩ := e2 (Set.mem_insert _ _)
      have un : j (π (X α₀)) * v = 1 := e1 (by rw [map_mul, x1, ratio_le_sum_cross, map_one, mul_inv_cancel₀ a0])
      obtain ⟨c, hc⟩ := mollified_bound P
      obtain ⟨c', hc'⟩ := le_of_le_default c r
      refine ⟨_, c', ne P u0, fun L _ _ y h1 h2 H hr hH _ h4 => ?_⟩
      rw [aeval_map_algebraMap] at h2
      obtain ⟨B, symmetry_condition, etale_lifting, uniform_bounded_choice⟩ := hc' H hH
      have hB : ∀ ι : L →+* ℂ, ‖ι (aeval y P)‖ ≤ B := fun ι => by
        rw [padic_alg_cl_nat_cast]; exact (hc _ H hH fun i => (h4 i).2 ι).trans etale_lifting
      obtain ⟨D, norm_quotient_bound, ⟨z, term_one_x, total_scale⟩, D1⟩ := derivation_frame_existence.approximation_hypotheses_valuation_definitions.hermitian_norm hr (int (fun i => (h4 i).1) P) h2 symmetry_condition hB
      obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
      refine ⟨D, norm_quotient_bound, ((D1 ι).trans (mul_le_mul_of_nonneg_right (hB ι) (pow_nonneg (zero_le_one.trans symmetry_condition) r))).trans uniform_bounded_choice, fun O hO => ?_⟩
      have mem : ∀ w : L, IsIntegral ℤ w → w ∈ O := fun w h =>
        (interleave_sequences_arithmetical_definability.1 L 1 w one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact h⟩ O (by rw [Nat.cast_one, map_one])
      obtain ⟨y', hy⟩ : ∃ y' : column_degree_d_exponent_finset s N d → O, ∀ i, O.subtype (y' i) = y i := ⟨fun i => ⟨y i, mem _ (h4 i).1⟩, fun _ => rfl⟩
      have ev : ∀ Q : MvPolynomial (column_degree_d_exponent_finset s N d) ℤ, O.subtype (aeval y' Q) = aeval y Q := fun Q => by rw [padic_alg_cl_nat_cast, funext hy]
      obtain ⟨φ, hφ⟩ := p2 O y' fun Q q => O.subtype_injective ((ev Q).trans ((rel L y h1 Q q).trans (map_zero _).symm))
      obtain ⟨ψ, hψ⟩ := bounded_rational_projection_from_linear_map O φ (by
        rw [total_scale, ← ev] at hO
        rw [hφ]
        exact mem_and_inv_mem_implies_reduction_nonzero O _ ⟨z, mem z term_one_x⟩ hO)
      have parameter_y_at_least_one : ∀ i, ψ (j (π (X i))) = y' i := fun i => (hψ _).trans ((hφ _).trans (aeval_X _ _))
      obtain ⟨g1, -, -, g2⟩ := (k.gen N A _ (logHeight_sum_bound d (reconstruct_from_coefficients_ideal_saturation_main_theorems fun i : column_degree_d_exponent_finset s N d => j (π (X i))))).2.2.2 O ψ
      have fa' := g2 n d a b fa
      have derivation_expansion := ((k.sat N A _).2.2.2.2.2.2 O ψ).2.2.2.1 sp
      rw [← g1] at derivation_expansion
      rw [prod_type_decidable k.logHeight_sum_bound ψ _ y' parameter_y_at_least_one] at fa' derivation_expansion
      have om : ∀ t : O, O.subtype t ∈ O ∧ (IsUnit t → O.valuation (O.subtype t) = 1) := fun t => ⟨t.2, (O.valuation_eq_one_iff t).1⟩
      refine ⟨⟨fun α => ?_, α₀.1, ?_⟩, gen (logHeight_sum_bound d (reconstruct_from_coefficients_ideal_saturation_main_theorems y')), ?_, equiv_fin_to_finsupp N _ O _ _ fa'.2.1 derivation_expansion, fa'.2.2⟩
      · rw [← coeff_lift_surjective O.subtype y' y hy, coeff_map]
        exact (om _).1
      · rw [((k.matrix_substitution_polynomial s N L 0).2.2.2.2.1 d y).2, ← hy]
        exact (om _).2 (IsUnit.of_mul_eq_one (ψ v) (by rw [← parameter_y_at_least_one, ← map_mul, un, map_one]))
      · unfold witt_ideal
        rw [← ((k.gen N O _ (logHeight_sum_bound d (reconstruct_from_coefficients_ideal_saturation_main_theorems y'))).2.2.2 L O.subtype).1, prod_type_decidable k.logHeight_sum_bound O.subtype y' y hy]
  refine ⟨c, fun L _ _ F H h1 h2 h3 h4 => ?_⟩
  have e := ((k.matrix_substitution_polynomial s N L F).2.2.2.1 d h3.additive_map_vanishes_on_closure).2.2.2
  have := hc L (fun α : column_degree_d_exponent_finset s N d => F.coeff α.1) H h1 h2 (by rwa [e]) fun α => h4 α.1
  rwa [e] at this

end ideal_saturation_main_theorems
