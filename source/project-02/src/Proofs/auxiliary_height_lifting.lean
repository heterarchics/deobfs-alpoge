module
public import Proofs.p_divisibility_property
public import Proofs.valuation_lift_polynomial
public import Proofs.scaled_height_bounds
import Proofs.iterate_bound_computability

@[expose] public section

noncomputable section

open entropy_decomposition_determinant NumberField Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_monomial_system (discr_log_bound_height_bound_monomial_system)

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {Γ : ℕ → ℕ} {F φ : Type} [Field F] [NumberField F] [Finite φ] {J : ℝ}

theorem auxiliary_height_bound_with_polynomials (hΓ : height_bound_auxiliary Γ) {ι : Type} [Finite ι] {x : ι → F} {i b : ℕ}
    (hd : finrank ℚ F ≤ Γ^[i] b) (left_kernel_of_one_minus_eps : 1 ≤ J) (hι : Nat.card ι ≤ Γ^[i] b) (hφ : Nat.card φ ≤ Γ^[i] b)
    (h₀ : 0 ∈ Set.range x) {Z : φ → Set (MvPolynomial ι ℤ)} {β : φ → MvPolynomial ι ℤ}
    (morphism_evaluation_at_points : ∀ f, ∀ r ∈ Z f, (mv_polynomial_size_measure ι).size r ≤ Γ^[i] b ∧ MvPolynomial.aeval x r ∈ Set.range x ∧
      (make_size_from_height_scaled F J).size (MvPolynomial.aeval x r) ≤ Γ^[i] b)
    (hβ : ∀ f, (mv_polynomial_size_measure ι).size (β f) ≤ Γ^[i] b ∧ MvPolynomial.aeval x (β f) ∈ Set.range x ∧
      (make_size_from_height_scaled F J).size (MvPolynomial.aeval x (β f)) ≤ Γ^[i] b ∧ MvPolynomial.aeval x (β f) ≠ 0)
    (h_bound_97 : has_p_divisibility_property (Γ^[i] b)
      (fun f => Ideal.Quotient.mk (Ideal.span (vanishing_ideal_set x (Γ^[i + 2] b))) '' Z f)
      fun f => Ideal.Quotient.mk (Ideal.span (vanishing_ideal_set x (Γ^[i + 2] b))) (β f))
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : discr_log_bound_height_bound_monomial_system F ≤ J / (Γ^[i + 3] b : ℕ))
    (hw : ∀ l, ∀ r ∈ Z (w l), l (MvPolynomial.aeval x r) ≤ 1)
    (hu : ∀ v, ∀ r ∈ Z (u v), v (MvPolynomial.aeval x r) ≤ Real.exp (J / (Γ^[i + 3] b : ℕ))) :
    logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => MvPolynomial.aeval x (β f)) u w < J / (Γ^[i + 2] b : ℕ) := by
  classical
  have hG := hΓ.1
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype φ := Fintype.ofFinite φ
  set I := Ideal.span (vanishing_ideal_set x (Γ^[i + 2] b))
  have hX : ∀ l r, (mv_polynomial_size_measure ι).size r ≤ Γ^[i] b → MvPolynomial.aeval x r = x l →
      Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r :=
    fun l r hr lead_neq_r => (holds_for_quotient_aeval x (Γ^[i + 2] b)).eq hG (i := i + 1) ((mv_poly_X_size_le_one l).trans hG.lam_ge_1)
      (hG.up hr (by omega)) (by simp [lead_neq_r])
  have h_rk_apply : ∀ l r, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r →
      x l = MvPolynomial.aeval x r := fun l r h => by
    have h' := aeval_vanishes_on_span x (Γ^[i + 2] b) _ (Ideal.Quotient.eq.1 h)
    rwa [map_sub, MvPolynomial.aeval_X, sub_eq_zero] at h'
  choose β' hβ' using fun f => (hβ f).2.1
  obtain ⟨o, ho⟩ := h₀
  let z : φ → ι → ι := fun f l =>
    if ∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r then l else o
  have h_eval_vanishes : ∀ f l, (∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r) → z f l = l :=
    fun f l h => by simp only [z, h, ↓reduceIte]
  have hz : ∀ f l, x (z f l) = 0 ∨ ∃ r ∈ Z f, x (z f l) = MvPolynomial.aeval x r := fun f l => by
    by_cases h : ∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r
    · obtain ⟨r, hr, hlr⟩ := h
      exact Or.inr ⟨r, hr, by rw [h_eval_vanishes f l ⟨r, hr, hlr⟩]; exact h_rk_apply l r hlr⟩
    · exact Or.inl (by simp only [z, h, ↓reduceIte, ho])
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
  have h_approx_bound_16 : ∀ y : F, (make_size_from_height_scaled F J).size y ≤ Γ^[i] b → ht y ≤ ((Γ^[i + 2] b : ℕ) : ℝ) * J := fun y hy => by
    rw [size_from_height_scaled_le_iff, max_eq_right left_kernel_of_one_minus_eps] at hy
    exact hy.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hG.lift_iterate_monotone (by omega) le_rfl)) j_squared_eq_neg_one)
  have hs : Γ (Γ^[i + 2] b) = Γ^[i + 3] b := (Function.iterate_succ_apply' Γ (i + 2) b).symm
  have hpf : p_adic_independence_condition_linear_recurrence_and_polynomial_bounds I z β' (Γ^[i + 2] b) := by
    refine has_p_divisibility_property.divisibility_implies_zeta_condition (Z := fun f => Ideal.Quotient.mk I '' Z f) ?_ ?_
    · intro p _ hp x₀
      obtain ⟨Φ, phi_zero, hΦ⟩ := h_bound_97.mono (hG.lift_iterate_monotone (by omega) le_rfl) p hp x₀
      exact ⟨Φ, phi_zero, fun f => by dsimp only; rw [hX (β' f) (β f) (hβ f).1 (hβ' f).symm]; exact hΦ f⟩
    · rintro f _ ⟨r, hr, rfl⟩
      obtain ⟨l, hl⟩ := (morphism_evaluation_at_points f r hr).2.1
      have hlr := hX l r (morphism_evaluation_at_points f r hr).1 hl.symm
      exact ⟨l, by dsimp only; rw [h_eval_vanishes f l ⟨r, hr, hlr⟩]; exact hlr⟩
  have key := hΓ.2 ι ι φ (vanishing_ideal_set x (Γ^[i + 2] b)) z β' (Γ^[i + 2] b)
    (lt_of_lt_of_le Nat.one_pos hG.lam_ge_1) (by rw [← Nat.card_eq_fintype_card]; exact hG.up hι (by omega))
    (by rw [← Nat.card_eq_fintype_card]; exact hG.up hι (by omega))
    (by rw [← Nat.card_eq_fintype_card]; exact hG.up hφ (by omega)) (fun q hq => hq.1) hpf F
    (hG.up hd (by omega)) J x u w (by rw [hs]; exact hD) (aeval_vanishes_on_span x _)
    (fun f l => (hz f l).elim (fun h => h_approx_bound_16 _ (by rw [h]; simp))
      fun ⟨r, hr, h⟩ => h_approx_bound_16 _ (by rw [h]; exact (morphism_evaluation_at_points f r hr).2.2))
    (fun f => h_approx_bound_16 _ (by rw [hβ' f]; exact (hβ f).2.2.1)) (fun f => by rw [hβ' f]; exact (hβ f).2.2.2)
    (fun l k => (hz (w l) k).elim (fun h => by rw [h]; simp) fun ⟨r, hr, h⟩ => by rw [h]; exact hw l r hr)
    (fun v k => (hz (u v) k).elim (fun h => by rw [h]; simpa using (Real.exp_pos _).le)
      fun ⟨r, hr, h⟩ => by rw [h, hs]; exact hu v r hr)
  have e : (fun f => MvPolynomial.aeval x (β f)) = fun f => x (β' f) := funext fun f => (hβ' f).symm
  rw [e]
  exact key

theorem height_bound_via_lifting (hΓ : height_bound_auxiliary Γ) {i b : ℕ} (hb : 0 < b) (hd : finrank ℚ F ≤ Γ^[i] b)
    (left_kernel_of_one_minus_eps : 1 ≤ J) (hφ : Nat.card φ ≤ Γ^[i] b) {Z : φ → Set F} {β : φ → F} {W : Set F}
    (hW : W.encard ≤ (Γ^[i] b : ℕ)) (hcard : ∀ f, (Z f).encard ≤ (Γ^[i] b : ℕ))
    (morphism_evaluation_at_points : ∀ f, ∀ z ∈ Z f, (make_size_from_height_scaled F J).size z ≤ Γ^[i] b) (hβ : ∀ f, (make_size_from_height_scaled F J).size (β f) ≤ Γ^[i] b)
    (hβ₀ : ∀ f, β f ≠ 0)
    (hlift : ∀ (R : Type) [CommRing R] (ν : subadditive_monotone_functional R) (ρ : R →+* F), ν.val_approximates_set ρ W →
      ∃ (Z₀ : φ → Set R) (β₀ : φ → R), (∀ f, ρ '' Z₀ f = Z f) ∧ (∀ f, ρ (β₀ f) = β f) ∧
        (∀ f, ∀ r ∈ Z₀ f, ν.size r ≤ Γ^[i] b) ∧ (∀ f, ν.size (β₀ f) ≤ Γ^[i] b) ∧
        ∀ (A : Type) [CommRing A] (π : R →+* A), kernel_vanishing_condition ν (Γ^[i] b) π ρ →
          has_p_divisibility_property (Γ^[i] b) (fun f => π '' Z₀ f) fun f => π (β₀ f))
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : discr_log_bound_height_bound_monomial_system F ≤ J / iterated_99_composition Γ b) (hi : i ≤ 1000)
    (hw : ∀ l, ∀ z ∈ Z (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ Z (u v), v z ≤ Real.exp (J / iterated_99_composition Γ b)) :
    logarithmic_height_sum_diophantine_approximation_framework_2 β u w < J / b := by
  classical
  have hG := hΓ.1
  let L : Set F := insert 0 (W ∪ (⋃ f, Z f) ∪ Set.range β)
  have hL : L.encard ≤ (Γ^[i + 4] b : ℕ) :=
    hG.encard_insert_iterate_bound 0 (hG.encard_union_iterate_bound (hG.encard_union_iterate_bound (hG.encard_monotone_iterate_bound hW (by omega))
      (hG.encard_iUnion_finite_bound hφ hcard)) (hG.encard_monotone_iterate_bound (hG.encard_range_finite_bound hφ β) (by omega)))
  have : Finite L := (Set.finite_of_encard_le_coe hL).to_subtype
  have forall_approx_cond_d : Nat.card L ≤ Γ^[i + 4] b := by
    rw [Nat.card_coe_set_eq]
    exact (Set.encard_le_coe_iff_finite_ncard_le.1 hL).2
  have det_bound : ∀ z ∈ W, z ∈ L := fun z hz => by simp [L, hz]
  have h_z_in_l : ∀ f, ∀ z ∈ Z f, z ∈ L := fun f z hz => by
    simp only [L, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion]
    exact Or.inr (Or.inl (Or.inr ⟨f, hz⟩))
  have h_lattice_closed : ∀ f, β f ∈ L := fun f => by simp [L]
  have hreach : (mv_polynomial_size_measure L).val_approximates_set
      (MvPolynomial.aeval (Subtype.val : L → F) : MvPolynomial L ℤ →ₐ[ℤ] F).toRingHom W :=
    fun z hz => ⟨MvPolynomial.X ⟨z, det_bound z hz⟩, mv_poly_X_size_le_one _, by simp⟩
  obtain ⟨Z₀, β₀, h_bounded_coeff_2, lift_condition, h_coeff_bounded_3, h_graded_ring_cond, h_bound_97⟩ := hlift (MvPolynomial L ℤ) (mv_polynomial_size_measure L) _ hreach
  have hmem : ∀ f, ∀ r ∈ Z₀ f, MvPolynomial.aeval (Subtype.val : L → F) r ∈ Z f := fun f r hr => by
    rw [← h_bounded_coeff_2 f]
    exact Set.mem_image_of_mem _ hr
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
  have h_level_relation : Γ^[i + 7] b ≤ iterated_99_composition Γ b := hG.bounded_iterate_implies_one_step (le_trans (by omega : i + 7 ≤ 1007) (by norm_num)) le_rfl
  have hpos : (0 : ℝ) < (Γ^[i + 7] b : ℕ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.one_pos hG.lam_ge_1)
  have gauss_valuation_on_polynomials : J / (iterated_99_composition Γ b : ℕ) ≤ J / (Γ^[i + 7] b : ℕ) :=
    div_le_div_of_nonneg_left j_squared_eq_neg_one hpos (Nat.cast_le.2 h_level_relation)
  have key := auxiliary_height_bound_with_polynomials (i := i + 4) hΓ (x := (Subtype.val : L → F)) (Z := Z₀) (β := β₀)
    (hG.up hd (by omega)) left_kernel_of_one_minus_eps forall_approx_cond_d (hG.up hφ (by omega)) ⟨⟨0, Set.mem_insert _ _⟩, rfl⟩
    (fun f r hr => ⟨hG.up (h_coeff_bounded_3 f r hr) (by omega), ⟨⟨_, h_z_in_l f _ (hmem f r hr)⟩, rfl⟩,
      hG.up (morphism_evaluation_at_points f _ (hmem f r hr)) (by omega)⟩)
    (fun f => by
      have e : MvPolynomial.aeval (Subtype.val : L → F) (β₀ f) = β f := lift_condition f
      rw [e]
      exact ⟨hG.up (h_graded_ring_cond f) (by omega), ⟨⟨β f, h_lattice_closed f⟩, rfl⟩, hG.up (hβ f) (by omega), hβ₀ f⟩)
    ((h_bound_97 _ (Ideal.Quotient.mk _) ((holds_for_quotient_aeval _ _).mono (hG.lift_iterate_monotone (by omega) le_rfl))).mono
      (hG.lift_iterate_monotone (by omega) le_rfl))
    u w (hD.trans gauss_valuation_on_polynomials) (fun l r hr => hw l _ (hmem _ r hr))
    fun v r hr => (hu v _ (hmem _ r hr)).trans (Real.exp_le_exp.2 gauss_valuation_on_polynomials)
  have e : (fun f => MvPolynomial.aeval (Subtype.val : L → F) (β₀ f)) = β := funext lift_condition
  rw [e] at key
  exact key.trans_le (div_le_div_of_nonneg_left j_squared_eq_neg_one (Nat.cast_pos.2 hb) (Nat.cast_le.2 (hG.le_iterate_self _ b)))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
