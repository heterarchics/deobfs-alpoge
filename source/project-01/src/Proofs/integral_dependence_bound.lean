import Proofs.irreducibility_framework
import Proofs.ring_hom_map_commute
import Proofs.alg_closed_specialization
import Proofs.valuation_subring_transfer_2
set_option autoImplicit false

open MvPolynomial derivation_frame_existence
namespace ideal_saturation_main_theorems
open integral_closure_localization_bounds valuation_subring_transfer_3

theorem valuation_subring_transfer_3.index_type_constructor (o : auxiliary_data_spectral_sl2_analytic) {N n d a b : ℕ} {A K J : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Fintype J]
    (G : J → exponential_map_posdef N A) (fa : homogeneous_effective_property n d a b (span_2 (algebraMap A K) G)) (sp : has_rational_expansion (gen (span_2 (algebraMap A K) G))) : ∃ w ≠ (0 : A),
      ∀ (L : Type) [Field L] (φ : A →+* L) (O : ValuationSubring L) (z : L), φ w ≠ 0 → (∀ c, φ c ∈ O) → z ∈ O →
        witt_congruence_pair n a b O (φ w * z) (saturation_2 (gen (span_2 φ G))) := by
  have inj := IsFractionRing.injective A K
  have hG : ∀ j, (G j).IsHomogeneous d := fun j => IsHomogeneous.of_map inj (fa.1 j)
  have local_pairing_log : ∀ (B C : Type) [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C), span_2 g (span_2 f G) = span_2 (g.comp f) G :=
    fun B C _ _ f g => funext fun j => map_map f g (G j)
  have on : ∀ (L k : Type) [Field L] [Field k] (φ : A →+* L) (χ : L →+* k) (x : Fin N → k),
      is_pull_family (gen (span_2 φ G)) χ x ↔ x ≠ 0 ∧ ∀ j, eval₂ (χ.comp φ) x (G j) = 0 := fun L k _ _ φ χ x =>
    ((o.gen N L J (span_2 φ G)).1 k χ x).1.trans (and_congr_right' (forall_congr' fun j => (eval₂_map φ x χ (G j)).congr_left))
  obtain ⟨T, f, t⟩ := o.prop_finite_descent N n d a b K J _ fa
  obtain ⟨u, u0, A', _, j, e, e1, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map⟩ := implies_loc A T f
  have moment_generating_function : e.comp j = algebraMap A K := RingHom.ext phi_preserves_sum_condition
  obtain ⟨-, -, e_anticommutation, γ, can⟩ := t A' e (span_2 j G) e1 e2 (by rw [local_pairing_log, moment_generating_function])
  obtain ⟨v, v0, γ₀, hγ⟩ := den e1 phi_preserves_sum_condition fun q : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ q.1 q.2
  have left_cancel_J_mul_Jprime : Function.Injective j := fun x y h => inj (by rw [← phi_preserves_sum_condition, ← phi_preserves_sum_condition, h])
  have ho : ∀ q, (γ₀ q).IsHomogeneous (e_anticommutation + a * (n + 1) + b) := fun q => IsHomogeneous.of_map left_cancel_J_mul_Jprime (by
    rw [hγ]
    exact (can.1 _ _).C_mul _)
  have cn : ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → φ v ≠ 0 → exists_good_kahler_form n a b e_anticommutation (gen (span_2 φ G)) fun l S => map φ (γ₀ (l, S)) := by
    intro L _ φ hu ratio_le_sum_cross
    obtain ⟨ψ, hψ⟩ := bounded_rational_projection_from_linear_map L φ hu.isUnit
    obtain rfl : φ = ψ.comp j := RingHom.ext fun c => (hψ c).symm
    have c1 := ((o.sat N A' (gen (span_2 j G))).2.2.2.2.2.2 L ψ).2.2.1 n a b e_anticommutation γ can
    rw [← ((o.gen N A' J (span_2 j G)).2.2.2 L ψ).1, local_pairing_log] at c1
    refine ⟨fun l S => (ho _).map _, fun k _ χ x x0 hx => ?_⟩
    obtain ⟨w, c, li, s, c0, hc⟩ := c1.2 k χ x x0 hx
    refine ⟨w, χ (ψ (j v)) * c, li, s, mul_ne_zero ((map_ne_zero χ).2 ratio_le_sum_cross) c0, fun l S => ?_⟩
    have h : eval₂ χ x (map ψ (γ l S)) = _ := hc l S
    show eval₂ χ x (map (ψ.comp j) (γ₀ (l, S))) = _
    rw [← map_map, hγ, map_mul, map_C, eval₂_mul, eval₂_C, h]
    ring
  obtain ⟨u₁, e₁, u1, h1⟩ := o.factorial_from_nonvanishing N A (J ⊕ Fin N × (Fin a → Fin (n + 1) → Fin N)) K (Sum.elim G γ₀)
    (Sum.elim (fun _ => d) fun _ => e_anticommutation + a * (n + 1) + b) (algebraMap A K) (Sum.forall.2 ⟨hG, ho⟩) fun k _ ψ x hx => by
      have z := ((o.gen N A _ (Sum.elim G γ₀)).1 k _ x).1.1 hx
      have h_valid_index := (on K k _ ψ x).2 ⟨z.1, fun j => z.2 (.inl j)⟩
      have large_bound_formula := cn K _ ((map_ne_zero_iff _ inj).2 u0) ((map_ne_zero_iff _ inj).2 v0)
      obtain ⟨w, c, li, s, -, -⟩ := large_bound_formula.2 k ψ x h_valid_index.1 h_valid_index.2
      obtain ⟨l, S, h⟩ := ((o.ideal_char_result N n a b e_anticommutation K J _ _ fa.2.1 ((((o.gen N K J _).1 k ψ x).2 h_valid_index).2 n w ⟨li, s⟩).1 large_bound_formula.1).1 large_bound_formula k ψ x h_valid_index).1
      exact h ((eval₂_map _ x ψ _).trans (z.2 (.inr (l, S))))
  have st := IsScalarTower.algebraMap_eq A K (AlgebraicClosure K)
  have : Algebra.IsAlgebraic A (AlgebraicClosure K) := ⟨fun y => (IsFractionRing.isAlgebraic_iff A K _).2 (Algebra.IsAlgebraic.isAlgebraic y)⟩
  have choice_alpha_exponential_bound : Function.Injective (algebraMap A (AlgebraicClosure K)) := by
    rw [st]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp inj
  obtain ⟨t, t0, ht⟩ := matrix_factorization_consequence (Ω := AlgebraicClosure K) (fun k _ _ φ => alg_closed_specialization_extension.ext (fun x y h => choice_alpha_exponential_bound (congrArg Subtype.val h)) φ) hG
    fun l h => sp _ (algebraMap K _) l fun x hx => h x fun j => by
      rw [aeval_def, st]
      exact ((on K _ _ _ x).1 hx).2 j
  refine ⟨u * v * u₁ * t, mul_ne_zero (mul_ne_zero (mul_ne_zero u0 v0) fun h => u1 (by rw [h, map_zero])) t0, fun L _ φ O z h0 hφ hz => ?_⟩
  have k_nonneg_2 := h0
  simp only [map_mul, mul_ne_zero_iff] at k_nonneg_2
  have multi_index_sub_add_single := fun (k : Type) [Field k] (χ : L →+* k) x => ((o.sat N L (gen (span_2 φ G))).2.2.2.1 k χ x).1.trans (on L k φ χ x)
  refine ⟨⟨e_anticommutation, _, ((o.sat N L _).2.2.2.2.2.1 n a b e_anticommutation _).2 (cn L φ k_nonneg_2.1.1.1 k_nonneg_2.1.1.2), fun l S α => (coeff_map φ _ α).symm ▸ hφ _,
    fun L' _ χ O' x cm hx witt_index_inl ⟨i, exists_measurable⟩ => ?_⟩, fun l _ li => ?_⟩
  · subst cm
    by_contra! h
    have le : O'.valuation (χ (φ (u * v * u₁ * t) * z)) ≤ O'.valuation (χ.comp φ u₁) :=
      valuation_le_of_comap_le O' (z := χ (φ (u * v * t) * z)) (by simp only [map_mul, RingHom.comp_apply]; ring) (mul_mem (hφ (u * v * t)) hz :)
    have poly_f : 0 < O'.valuation (χ.comp φ u₁) := zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero χ).2 k_nonneg_2.1.2))
    have := small (f := χ.comp φ) (O := O') hφ witt_index_inl (G := Sum.elim G γ₀) poly_f (Sum.forall.2 ⟨fun j => by
      rw [Sum.elim_inl, ((multi_index_sub_add_single L' χ x).1 hx).2 j, map_zero]
      exact poly_f, fun q => by
      rw [Sum.elim_inr, ← eval₂_map]
      exact (h q.1 q.2).trans_le le⟩) (h1 i)
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow, exists_measurable, one_pow, mul_one] at this
    exact lt_irrefl _ this
  · obtain ⟨L', _, χ, O', x, rfl, x0, hx, witt_index_inl, le⟩ := ht L φ O l k_nonneg_2.2 hφ li
    exact ⟨L', inferInstance, χ, O', x, rfl, (multi_index_sub_add_single L' χ x).2 ⟨x0, hx⟩, witt_index_inl, (valuation_le_of_comap_le O' (z := χ (φ (u * v * u₁) * z))
      (by simp only [map_mul]; ring) (mul_mem (hφ (u * v * u₁)) hz :)).trans le⟩

theorem auxiliary_data_implies_bounded_denominator : auxiliary_data_spectral_sl2_analytic → bounded_denominator_existence_ideal_saturation_main_theorems := by
  intro o s N n d a b r
  obtain ⟨c, hc⟩ := o.finite_prime_ideal_witness (column_degree_d_exponent_finset s N d) (fun c L _ _ y => ∀ H : ℝ, Module.finrank ℚ L ≤ r → 1 ≤ H → good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems y) → (∀ α, bounded_growth_embeddings H (y α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, witt_congruence_pair n a b O (D : L) (witt_ideal d (reconstruct_from_coefficients_ideal_saturation_main_theorems y)))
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
      · obtain ⟨u, u0, hu⟩ := o.fraction_ring_transfer_2 s N n d a b A₀ K (reconstruct_from_coefficients_ideal_saturation_main_theorems fun i : column_degree_d_exponent_finset s N d => π (X i)) ((o.matrix_substitution_polynomial s N A₀ 0).2.2.2.2.1 d _).1
        obtain ⟨P, rfl⟩ := coeff_map_sum u
        refine ⟨_, 0, ne P u0, fun L _ _ y h1 h2 H _ _ h3 _ => (g ?_).elim⟩
        obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
        rw [aeval_map_algebraMap, ← hφ] at h2
        rw [← coeff_lift_surjective φ (fun i => π (X i)) y fun i => (hφ _).trans (aeval_X _ _)] at h3
        rw [← coeff_lift_surjective _ _ x x0]
        exact hu L φ h2 h3
      have upper_triangular_forces_zero_column := g.nice
      rw [← prod_type_decidable o.logHeight_sum_bound (algebraMap A₀ K) (fun i => π (X i)) x x0] at upper_triangular_forces_zero_column
      obtain ⟨w, kronecker_delta_index, hw⟩ := index_type_constructor o _ upper_triangular_forces_zero_column.1 upper_triangular_forces_zero_column.2.1
      obtain ⟨P, rfl⟩ := coeff_map_sum w
      obtain ⟨c, hc⟩ := mollified_bound P
      obtain ⟨c', hc'⟩ := le_of_le_default c r
      refine ⟨_, c', ne P kronecker_delta_index, fun L _ _ y h1 h2 H hr hH _ h4 => ?_⟩
      rw [aeval_map_algebraMap] at h2
      obtain ⟨B, symmetry_condition, etale_lifting, uniform_bounded_choice⟩ := hc' H hH
      have hB : ∀ ι : L →+* ℂ, ‖ι (aeval y P)‖ ≤ B := fun ι => by
        rw [padic_alg_cl_nat_cast]; exact (hc _ H hH fun i => (h4 i).2 ι).trans etale_lifting
      obtain ⟨D, norm_quotient_bound, ⟨z, term_one_x, total_scale⟩, D1⟩ := derivation_frame_existence.approximation_hypotheses_valuation_definitions.hermitian_norm hr (int (fun i => (h4 i).1) P) h2 symmetry_condition hB
      obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
      refine ⟨D, norm_quotient_bound, ((D1 ι).trans (mul_le_mul_of_nonneg_right (hB ι) (pow_nonneg (zero_le_one.trans symmetry_condition) r))).trans uniform_bounded_choice, fun O => ?_⟩
      have mem : ∀ w : L, IsIntegral ℤ w → w ∈ O := fun w h =>
        (o.valuation_facts.1 L 1 w one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact h⟩ O (by rw [Nat.cast_one, map_one])
      obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
      have := hw L φ O z ((hφ P).trans_ne h2) (coeff_map_sum.forall.2 fun Q => by
        rw [hφ]
        exact mem _ (int (fun i => (h4 i).1) Q)) (mem z term_one_x)
      rw [prod_type_decidable o.logHeight_sum_bound φ _ y fun i => (hφ _).trans (aeval_X _ _), hφ, ← total_scale] at this
      exact this
  refine ⟨c, fun L _ _ F H h1 h2 h3 h4 => ?_⟩
  have e := ((o.matrix_substitution_polynomial s N L F).2.2.2.1 d h3.additive_map_vanishes_on_closure).2.2.2
  have := hc L (fun α : column_degree_d_exponent_finset s N d => F.coeff α.1) H h1 h2 (by rwa [e]) fun α => h4 α.1
  rwa [e] at this

end ideal_saturation_main_theorems
