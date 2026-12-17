import Mathlib
import Proofs.weierstrass_elliptic_functions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_action_and_filtration

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z MvPolynomial

noncomputable section

section Graded

variable {σ : Type}

def fast_growing_structure (A : Set σ) (g : σ → ℕ) (N : ℕ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  restrictSupport ℂ {s | (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N}

variable {A : Set σ} {g : σ → ℕ}

theorem monotone_of_graded_component {N N' : ℕ} (h : N ≤ N') {p : MvPolynomial σ ℂ} (hp : p ∈ fast_growing_structure A g N) :
    p ∈ fast_growing_structure A g N' := by
  rw [fast_growing_structure, mem_restrictSupport_iff] at hp ⊢
  intro s hs
  exact ⟨(hp hs).1, (hp hs).2.trans h⟩

theorem filtered_poly_mul {N N' : ℕ} {p q : MvPolynomial σ ℂ} (hp : p ∈ fast_growing_structure A g N) (hq : q ∈ fast_growing_structure A g N') :
    p * q ∈ fast_growing_structure A g (N + N') := by
  classical
  rw [fast_growing_structure, mem_restrictSupport_iff] at hp hq ⊢
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q hs)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp [(hp ha).1 x hx, (hq hb).1 x hx]
  · rw [map_add]
    exact Nat.add_le_add (hp ha).2 (hq hb).2

theorem filtered_poly_constant (c : ℂ) : (C c : MvPolynomial σ ℂ) ∈ fast_growing_structure A g 0 := by
  classical
  rw [fast_growing_structure, mem_restrictSupport_iff]
  intro s hs
  rw [C_apply] at hs
  have := support_monomial_subset hs
  rw [Finset.mem_singleton] at this
  subst this
  simp

theorem filtered_poly_variable {x : σ} (hx : x ∈ A) : (X x : MvPolynomial σ ℂ) ∈ fast_growing_structure A g (g x) := by
  classical
  rw [fast_growing_structure, mem_restrictSupport_iff]
  intro s hs
  rw [support_X, Finset.coe_singleton, Set.mem_singleton_iff] at hs
  subst hs
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hy hx
  · rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp

theorem filtered_poly_pow {N : ℕ} {p : MvPolynomial σ ℂ} (hp : p ∈ fast_growing_structure A g N) (n : ℕ) :
    p ^ n ∈ fast_growing_structure A g (n * N) := by
  induction n with
  | zero => simpa using filtered_poly_constant (A := A) (g := g) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact filtered_poly_mul ih hp

theorem product_moderate_growth {ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℂ) (a : ι → ℕ)
    (h : ∀ i ∈ t, f i ∈ fast_growing_structure A g (a i)) : (∏ i ∈ t, f i) ∈ fast_growing_structure A g (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using filtered_poly_constant (A := A) (g := g) 1
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact filtered_poly_mul (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem filtered_poly_linear_map {τ : Type} {B : Set τ} {g' : τ → ℕ} {N N' : ℕ}
    (φ : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (h : ∀ (s : σ →₀ ℕ) (c : ℂ), (∀ x, x ∉ A → s x = 0) → Finsupp.weight g s ≤ N →
      φ (monomial s c) ∈ fast_growing_structure B g' N') {p : MvPolynomial σ ℂ} (hp : p ∈ fast_growing_structure A g N) :
    φ p ∈ fast_growing_structure B g' N' := by
  rw [fast_growing_structure, mem_restrictSupport_iff] at hp
  rw [p.as_sum, map_sum]
  exact Submodule.sum_mem _ fun s hs => h s _ (hp hs).1 (hp hs).2

theorem filtered_poly_pderiv {N : ℕ} (x : σ) {p : MvPolynomial σ ℂ} (hp : p ∈ fast_growing_structure A g N) :
    pderiv x p ∈ fast_growing_structure A g N := by
  classical
  refine filtered_poly_linear_map (B := A) (g' := g) (pderiv x).toLinearMap (fun s c hA hw => ?_) hp
  show pderiv x (monomial s c) ∈ _
  rw [pderiv_monomial, fast_growing_structure, mem_restrictSupport_iff]
  intro t ht
  have ht' := support_monomial_subset ht
  rw [Finset.mem_singleton] at ht'
  subst ht'
  refine ⟨fun y hy => ?_, ?_⟩
  · simp [hA y hy]
  · refine le_trans ?_ hw
    have hle : s - Finsupp.single x 1 ≤ s := tsub_le_self
    have := congrArg (Finsupp.weight g) (add_tsub_cancel_of_le hle)
    rw [map_add] at this
    omega

theorem filtered_poly_aeval {N : ℕ} (P : Polynomial ℂ) {q : MvPolynomial σ ℂ} (hq : q ∈ fast_growing_structure A g 0) :
    Polynomial.aeval q P ∈ fast_growing_structure A g N := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact monotone_of_graded_component (Nat.zero_le _) (by simpa using filtered_poly_pow hq i)

theorem weight_condition_iff {N : ℕ} {p : MvPolynomial σ ℂ} :
    p ∈ fast_growing_structure A g N ↔ ∀ s ∈ p.support, (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N := by
  rw [fast_growing_structure, mem_restrictSupport_iff]
  rfl

end Graded

def filtered_set_from_finset (J : Finset (Fin 4)) : Set (Fin 8 ⊕ Fin 8) := {x | ∀ k, x = Sum.inl k → k ∈ upper_to_real_block J}

def weight_fn_split : Fin 8 ⊕ Fin 8 → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

theorem cast_add_in_image {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.castAdd 4 i ∈ upper_to_real_block J :=
  ⟨i, hi, Or.inl rfl⟩

theorem nat_add_in_image {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.natAdd 4 i ∈ upper_to_real_block J :=
  ⟨i, hi, Or.inr rfl⟩

theorem in_filtered_set_lambda_action_and_filtration_2 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : variable_inl i ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split 1 :=
  filtered_poly_variable (g := weight_fn_split) (fun k hk => by cases hk; exact cast_add_in_image hi)

theorem in_filtered_set_lambda_action_and_filtration_3 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : shifted_power_bound i ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split 1 :=
  filtered_poly_variable (g := weight_fn_split) (fun k hk => by cases hk; exact nat_add_in_image hi)

theorem basis_elem_in_filtered_ring {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : variable_inr i ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split N :=
  monotone_of_graded_component (Nat.zero_le _) (filtered_poly_variable (g := weight_fn_split) (fun k hk => by cases hk))

theorem alt_basis_elem_in_filtered_ring {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : coefficient_inl i ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split N :=
  monotone_of_graded_component (Nat.zero_le _) (filtered_poly_variable (g := weight_fn_split) (fun k hk => by cases hk))

theorem linear_form_in_filtered_ring_level_3 (l : ℂ) {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) :
    discriminant_like_polynomial_taylor_shift_ideal_variety l i ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split 3 := by
  have h1 : shifted_power_bound i - coefficient_inl i ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split 1 := Submodule.sub_mem _ (in_filtered_set_lambda_action_and_filtration_3 hi) (alt_basis_elem_in_filtered_ring i)
  have h2 : variable_inl i - variable_inr i ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split 1 := Submodule.sub_mem _ (in_filtered_set_lambda_action_and_filtration_2 hi) (basis_elem_in_filtered_ring i)
  have h3 : MvPolynomial.C (a_le_t_minus_invR_times_J_t_eq_one l) + variable_inl i + variable_inr i ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (monotone_of_graded_component (Nat.zero_le _) (filtered_poly_constant _)) (in_filtered_set_lambda_action_and_filtration_2 hi))
      (basis_elem_in_filtered_ring i)
  have := filtered_poly_mul h3 (filtered_poly_pow h2 2)
  exact Submodule.sub_mem _ (monotone_of_graded_component (by norm_num) (filtered_poly_pow h1 2)) this

theorem mv_poly_eval_in_filtered_ring (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ)
    (hF : ∀ i, F.degreeOf i < D) : automorphic_data_axioms l J D F ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split (12 * D) := by
  refine Submodule.sum_mem _ fun m hm => ?_
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      (if i ∈ J then (variable_inl i - variable_inr i) ^ (2 * D - 2 * m i) * discriminant_like_polynomial_taylor_shift_ideal_variety l i ^ m i else variable_inr i ^ m i) ∈
        fast_growing_structure (filtered_set_from_finset J) weight_fn_split (3 * D) := by
    intro i _
    have hmi : m i < D := lt_of_le_of_lt (monomial_le_degreeOf i hm) (hF i)
    split_ifs with hi
    · have h2 : variable_inl i - variable_inr i ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split 1 := Submodule.sub_mem _ (in_filtered_set_lambda_action_and_filtration_2 hi) (basis_elem_in_filtered_ring i)
      refine monotone_of_graded_component ?_ (filtered_poly_mul (filtered_poly_pow h2 _) (filtered_poly_pow (linear_form_in_filtered_ring_level_3 l hi) _))
      omega
    · exact monotone_of_graded_component (Nat.zero_le _) (by simpa using filtered_poly_pow (basis_elem_in_filtered_ring (J := J) (N := 0) i) (m i))
  have := product_moderate_growth Finset.univ _ (fun _ => 3 * D) hfac
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  have h12 : 4 * (3 * D) = 12 * D := by ring
  rw [h12] at this
  simpa using filtered_poly_mul (filtered_poly_constant (A := filtered_set_from_finset J) (g := weight_fn_split) (F.coeff m)) this

theorem operator_preserves_filtration {l : ℂ} (Λ : lattice_relation_data l) {J : Finset (Fin 4)} {N : ℕ} (i : Fin 4) {q : eighteen_var_poly_ring}
    (hq : q ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split N) : coordinate_derivation_taylor_shift_ideal_variety Λ i q ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split N := by
  simp only [coordinate_derivation_taylor_shift_ideal_variety, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.add_mem _ ?_ ?_
  · rw [two_mul, add_mul]
    have := filtered_poly_mul (alt_basis_elem_in_filtered_ring (J := J) (N := 0) i) (filtered_poly_pderiv (Sum.inr (Fin.castAdd 4 i)) hq)
    rw [zero_add] at this
    exact Submodule.add_mem _ this this
  · have := filtered_poly_mul (filtered_poly_aeval (N := 0) (Polynomial.derivative (Λ.A_factorial_bound i)) (basis_elem_in_filtered_ring (J := J) (N := 0) i))
      (filtered_poly_pderiv (Sum.inr (Fin.natAdd 4 i)) hq)
    rwa [zero_add] at this

theorem vector_operator_preserves_filtration {l : ℂ} (Λ : lattice_relation_data l) {J : Finset (Fin 4)} {N : ℕ} (v : Fin 4 → ℂ) {q : eighteen_var_poly_ring}
    (hq : q ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split N) : weighted_derivation_taylor_shift_ideal_variety Λ v q ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split N := by
  have key : ∀ t : Finset (Fin 4), (∑ i ∈ t, v i • coordinate_derivation_taylor_shift_ideal_variety Λ i) q ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split N := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (operator_preserves_filtration Λ j hq)) ih
  exact key Finset.univ

theorem multi_index_operator_preserves_filtration {l : ℂ} (Λ : lattice_relation_data l) {J : Finset (Fin 4)} {N : ℕ} (κ : Fin 2 → ℕ) {q : eighteen_var_poly_ring}
    (hq : q ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split N) : iterated_derivation_composition_taylor_shift_ideal_variety Λ κ q ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split N := by
  have it : ∀ (v : Fin 4 → ℂ) (k : ℕ) (r : eighteen_var_poly_ring), r ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split N →
      (⇑(weighted_derivation_taylor_shift_ideal_variety Λ v))^[k] r ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split N := by
    intro v k
    induction k with
    | zero => intro r hr; simpa using hr
    | succ k ih =>
      intro r hr
      rw [Function.iterate_succ_apply']
      exact vector_operator_preserves_filtration Λ v (ih r hr)
  exact it _ _ _ (it _ _ _ hq)

theorem spec_left_injection_is_variable (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inl k)) = X k := by
  simp [spec]

theorem spec_right_injection_is_constant (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inr k)) = C (a k) := by
  simp [spec]

theorem spec_maps_into_filtered_ring {J : Finset (Fin 4)} {N : ℕ} (a : Fin 8 → ℂ) {q : eighteen_var_poly_ring}
    (hq : q ∈ fast_growing_structure (filtered_set_from_finset J) weight_fn_split N) : spec a q ∈ fast_growing_structure (upper_to_real_block J) (fun _ => 1) N := by
  classical
  refine filtered_poly_linear_map (spec a).toLinearMap (fun s c hA hw => ?_) hq
  show spec a (monomial s c) ∈ _
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hfac : ∀ x ∈ s.support, spec a (X x ^ s x) ∈ fast_growing_structure (upper_to_real_block J) (fun _ => 1) (s x * weight_fn_split x) := by
    intro x _
    rw [map_pow]
    rcases x with k | k
    · rw [spec_left_injection_is_variable]
      by_cases hk : k ∈ upper_to_real_block J
      · have := filtered_poly_pow (filtered_poly_variable (A := upper_to_real_block J) (g := fun _ => 1) hk) (s (Sum.inl k))
        simpa only [weight_fn_split, Sum.elim_inl] using this
      · have h0 : s (Sum.inl k) = 0 := hA _ (fun h => hk (h k rfl))
        rw [h0, pow_zero, zero_mul]
        simpa using filtered_poly_constant (A := upper_to_real_block J) (g := fun _ => 1) (1 : ℂ)
    · rw [spec_right_injection_is_constant]
      have := filtered_poly_pow (filtered_poly_constant (A := upper_to_real_block J) (g := fun _ => 1) (a k)) (s (Sum.inr k))
      simpa only [weight_fn_split, Sum.elim_inr, mul_zero] using this
  have := product_moderate_growth s.support _ _ hfac
  have hw' : ∑ x ∈ s.support, s x * weight_fn_split x = Finsupp.weight weight_fn_split s := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hw'] at this
  have hC : spec a (C c) = C c := by rw [spec, aeval_C, algebraMap_eq]
  rw [hC]
  have h2 := filtered_poly_mul (filtered_poly_constant (A := upper_to_real_block J) (g := fun _ => 1) c) this
  rw [zero_add] at h2
  exact monotone_of_graded_component hw h2

theorem filtered_ring_element_supported_bounded_degree {J : Finset (Fin 4)} {N : ℕ} {b : hermitian_complex_structure} (hb : b ∈ fast_growing_structure (upper_to_real_block J) (fun _ => 1) N) :
    b ∈ MvPolynomial.supported ℂ (upper_to_real_block J) ∧ b.totalDegree ≤ N := by
  rw [weight_condition_iff] at hb
  constructor
  · rw [mem_supported]
    intro k hk
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hk
    obtain ⟨d, hd, factorial_divisibility_preservation⟩ := hk
    by_contra hn
    exact (Finsupp.mem_support_iff.mp factorial_divisibility_preservation) ((hb d hd).1 k hn)
  · rw [totalDegree]
    refine Finset.sup_le fun d hd => ?_
    have := (hb d hd).2
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_action_and_filtration

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.Z elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_action_and_filtration

theorem main_result_instance_weierstrass_period_bounds : Z.basis_support_degree_bound := by
  intro l Λ F D n p J Γ p1 hF b hb
  obtain ⟨κ, z, _, _, rfl⟩ := hb
  exact filtered_ring_element_supported_bounded_degree (spec_maps_into_filtered_ring _ (multi_index_operator_preserves_filtration Λ κ (mv_poly_eval_in_filtered_ring l J D F hF)))

end elliptic_torsion_conjecture.weierstrass_period_bounds

