import Proofs.witt_vector_approximation
import Proofs.teichmuller_monomial_valuation
import Proofs.graded_submodule_witt_vectors

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem norm_le_monotone (hL : valuation_filtration_witt_vectors.witt_filter_properties) {c c' : ℝ} {a : WittVector p S} (h :
    valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a)
    (hc : c ≤ c') : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem witt_vector_bound_monotone_nat (hL : valuation_filtration_witt_vectors.witt_filter_properties) {c c' : ℕ} {a : WittVector p S}
    (h : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a)
    (hc : c ≤ c') : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c' a :=
  norm_le_monotone hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem witt_vector_bound_zero (c : ℝ) : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem witt_vector_bound_single_term (hL : valuation_filtration_witt_vectors.witt_filter_properties) (l : η) : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x
    ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

private theorem integral_elem_of_int (hL : valuation_filtration_witt_vectors.witt_filter_properties) (c : ℕ) (m : ℤ) :
    valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (m : WittVector p S) :=
  norm_le_monotone hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem integral_add_witt_vector_approximation_2 (hL : valuation_filtration_witt_vectors.witt_filter_properties) {c : ℕ} {a b : WittVector p S} (ha :
    valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a)
    (hb : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c b) : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem integral_neg_witt_vector_approximation_2 (hL : valuation_filtration_witt_vectors.witt_filter_properties) {c : ℕ} {a : WittVector p S} (ha :
    valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a) :
    valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem integral_mul_witt_vector_approximation_2 (hL : valuation_filtration_witt_vectors.witt_filter_properties) {c c' : ℕ} {a b : WittVector p S}
    (ha : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a)
    (hb : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c' b) : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x (c + c' : ℕ) (a *
        b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem integral_finset_sum_witt_vector_approximation_2 (hL : valuation_filtration_witt_vectors.witt_filter_properties) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (f i)) : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (∑ i ∈
        s, f i) :=
  Finset.sum_induction f (valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c)
      (fun _ _ => integral_add_witt_vector_approximation_2 hL) (witt_vector_bound_zero _) h

private theorem integral_pow_witt_vector_approximation_2 (hL : valuation_filtration_witt_vectors.witt_filter_properties) {c : ℕ} {a : WittVector p S} (ha :
    valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a)
    (m : ℕ) :
    valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using integral_elem_of_int hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact integral_mul_witt_vector_approximation_2 hL ih ha

private theorem integral_poly_eval (hL : valuation_filtration_witt_vectors.witt_filter_properties) {c D : ℕ} (q : (WittVector p S)[X]) (θ :
    WittVector p S)
    (hq : ∀ m, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (q.coeff m)) (hθ : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c
        θ) (hD : q.natDegree ≤ D) :
    valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine integral_finset_sum_witt_vector_approximation_2 hL _ _ fun m hm => witt_vector_bound_monotone_nat hL
      (integral_mul_witt_vector_approximation_2 hL (hq m) (integral_pow_witt_vector_approximation_2 hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'

omit [CharP K p] in
private theorem norm_teichmuller {c : ℝ} {a : WittVector p S} (h : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x
    c a) :
    valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _

end Laws

section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem constant_coeff_eq_coeff_zero {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl

private theorem coeff_zero_pow {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← constant_coeff_eq_coeff_zero, map_pow, constant_coeff_eq_coeff_zero]

private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev u_idempotent : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem coeff_proj_eq (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem proj_injective {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeff_proj_eq, coeff_proj_eq, h]

private theorem proj_const_map_id (i : Fin N) (a : WittVector p Ω) : proj i (u_idempotent a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem proj_mk_coeff (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem proj_commutes_with_eval_witt_vector_approximation_2 (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map u_idempotent).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (u_idempotent (p := p) (Ω := Ω) (N := N)) = RingHom.id _ :=
      RingHom.ext (proj_const_map_id i)
  rw [this, Polynomial.map_id]

private theorem eval_coeff_zero_depends_on_coeff_zero_witt_vector_approximation_2 (q : (WittVector p Ω)[X]) {a b : WittVector p Ω}
    (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← constant_coeff_eq_coeff_zero a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← constant_coeff_eq_coeff_zero b, eval₂_at_apply]; rfl
  rw [ha, hb, h]

private theorem coeff_zero_of_sum_powers {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), u_idempotent (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← constant_coeff_eq_coeff_zero, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, constant_coeff_eq_coeff_zero, constant_coeff_eq_coeff_zero,
      WittVector.map_coeff]
  rfl

end Roots

private theorem field_polynomial_division_identity {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1),
        c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

section Bounds

private theorem growth_lower_bound_cube {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (x : ℕ) : (x + 2) ^ 3 ≤
    G x := by
  refine le_trans ?_ (hG.2 x)
  have h3 : 3 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2)
  calc (x + 2) ^ 3 ≤ (a + x + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

private theorem growth_linear_lower_bound {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (x : ℕ) : x + 2 ≤ G x :=
  le_trans (Nat.le_self_pow (by norm_num) _) (growth_lower_bound_cube hG x)

private theorem iterate_j_le_under_growth_condition {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (i x : ℕ) : x ≤ G^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (Nat.le_add_right _ 2) (growth_linear_lower_bound hG _))

private theorem growth_composite_bound {a : ℕ} {G G' : ℕ → ℕ} (hS : field_lifting_and_implicit_function a G G') {N M k c₂ c₄ : ℕ}
    (h₂ : c₂ ≤ G (N + 2)) (h₄ : c₄ ≤ G (1 + (1 + M * c₂ + M * (N + 2)))) :
    c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G' (N + M + k) := by
  obtain ⟨hG, hG'⟩ := hS
  have hc := growth_lower_bound_cube hG
  have hx := growth_linear_lower_bound hG
  set b := N + M + k with hb
  set y₁ := G b
  set y₂ := G y₁
  set y₃ := G y₂
  set y₄ := G y₃
  have e₁ := hx b
  have e₂ := hx y₁
  have e₃ := hx y₂
  have e₄ := hx y₃
  have hc₂ : c₂ ≤ y₂ := h₂.trans (hG.1 (by omega))
  have ht : 1 + (1 + M * c₂ + M * (N + 2)) ≤ y₃ := by
    have hM : M ≤ y₂ := by omega
    have hN : N + 2 ≤ y₂ := by omega
    have m₁ : M * c₂ ≤ y₂ * y₂ := Nat.mul_le_mul hM hc₂
    have m₂ : M * (N + 2) ≤ y₂ * y₂ := Nat.mul_le_mul hM hN
    have h_poly_ineq := hc y₂
    nlinarith
  have hc₄ : c₄ ≤ y₄ := h₄.trans (hG.1 ht)
  have hfin : c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G y₄ := by
    have hk : k ≤ y₄ := by omega
    have hN : N + 4 ≤ y₄ + 4 := by omega
    have m₁ : c₄ * k ≤ y₄ * y₄ := Nat.mul_le_mul hc₄ hk
    have m₂ : (N + 4) * (c₄ * k + 1) ≤ (y₄ + 4) * (y₄ * y₄ + 1) := Nat.mul_le_mul hN (by omega)
    have h_poly_ineq := hc y₄
    nlinarith
  have h5 : G y₄ = G^[5] b := rfl
  have h_sub_ne_zero : G^[5] b ≤ G^[9] b := by
    rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 5 (iterate_j_le_under_growth_condition hG 4 b)
  rw [h5] at hfin
  exact hfin.trans (h_sub_ne_zero.trans (hG' b))

end Bounds

theorem graph_property_transfer_main : graph_property_transfer_first_to_second_number_field_approximation_and_witt_vectors_3 := by
  intro a G G' hS hR N M n k hna hn
  obtain ⟨c₂, h_c2_exists, hc₂⟩ := hR N 2 n hna
  obtain ⟨c₄, h_witness_exists_2, hc₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n hna
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), growth_composite_bound hS h_c2_exists h_witness_exists_2,
      Nat.succ_pos _, ?_⟩
  intro p hp K hK h_eta η ζ Ω sym_implies tsupport_subset_x x ε Z b R hw hx morphism_evaluation_at_points h_intro_var_17
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have h_g_le_n : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : Fin N → Ω, v = fun i => (valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i).coeff 0 := ⟨_, rfl⟩
  have v_eq_de : ∀ i, v i = d i * e i := fun i => by
    simp only [boolean_component_weight, hd, he, valuation_filtration_witt_vectors.derivative_product_eval_times_element, ← hg, WittVector.mul_coeff_zero]
  have cons_le_sum_pairs : ∀ i, v i ≠ 0 := fun i => by rw [boolean_component_weight]; exact hw i
  have moller_character_formula : ∀ i, d i ≠ 0 := fun i => by
    have h := cons_le_sum_pairs i; rw [v_eq_de i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := cons_le_sum_pairs i; rw [v_eq_de i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, h_u0_le_u⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, h_u0_le_u]; exact mul_inv_cancel₀ (cons_le_sum_pairs i)
  have h_deg : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((1 : ℕ) : ℝ) (u_idempotent (x l))) →
        ∀ m, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((1 : ℕ) : ℝ) ((g.map u_idempotent).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [h_g_le_n] at h
      rw [hm, h1, map_one]
      simpa using integral_elem_of_int (K := K)   (n := n) (x := F) valuation_filtration_witt_vectors.witt_vector_property_placeholder 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (h_g_le_n ▸ hm), map_zero]; exact witt_vector_bound_zero _
  have h_witt_vector : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((1 : ℕ) : ℝ) (u_idempotent (x l))) →
        ∀ m, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((1 : ℕ) : ℝ) (((derivative g).map u_idempotent).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) :=
        by
      simpa using integral_elem_of_int (K := K) (n := n) (x := F) valuation_filtration_witt_vectors.witt_vector_property_placeholder 0 (m + 1)
    simpa using integral_mul_witt_vector_approximation_2 valuation_filtration_witt_vectors.witt_vector_property_placeholder (h_deg F hF (m + 1)) h1
  have nat_degree_bound_2 : (g.map (u_idempotent (N := N))).natDegree ≤ N := natDegree_map_le.trans h_g_le_n.le
  have term_vblmqd : ((derivative g).map (u_idempotent (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [h_g_le_n]; exact Nat.sub_le N 1))
  have h_witt_vector_prop_3 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((1 : ℕ) : ℝ) (u_idempotent (x l))) →
          valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((N + 1) * 1 : ℕ)
              (((derivative g).map u_idempotent).eval (WittVector.teichmuller p e)) :=
    fun F coroot_commutes_with_other_e hF => integral_poly_eval valuation_filtration_witt_vectors.witt_vector_property_placeholder _ _ (h_witt_vector F hF) coroot_commutes_with_other_e term_vblmqd
  have h_divides : (((derivative g).map u_idempotent).eval (WittVector.teichmuller p e)).coeff 0 = d :=
      funext fun i => by
    rw [coeff_proj_eq, proj_commutes_with_eval_witt_vector_approximation_2]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact eval_coeff_zero_depends_on_coeff_zero_witt_vector_approximation_2 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map u_idempotent).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, h_divides, WittVector.teichmuller_coeff_zero]
    funext i; exact (v_eq_de i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => u_idempotent (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have h_tich_coeff_bound : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
      witt_vector_bound_single_term valuation_filtration_witt_vectors.witt_vector_property_placeholder none
  have h_poly_comb_heights_2 : ∀ l, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₁ ((1 : ℕ) : ℝ) (u_idempotent (x l)) :=
      fun l => witt_vector_bound_single_term valuation_filtration_witt_vectors.witt_vector_property_placeholder (some l)
  have teichmuller_coeff_bound : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) :=
      witt_vector_bound_single_term valuation_filtration_witt_vectors.witt_vector_property_placeholder none
  have h_teichmuller_bound : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
      witt_vector_bound_single_term valuation_filtration_witt_vectors.witt_vector_property_placeholder (some none)
  have poly_comb_prop_heights : ∀ l, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ ((1 : ℕ) : ℝ) (u_idempotent (x l)) :=
      fun l => witt_vector_bound_single_term valuation_filtration_witt_vectors.witt_vector_property_placeholder (some (some l))
  have hv₁ : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := norm_teichmuller (integral_mul_witt_vector_approximation_2 valuation_filtration_witt_vectors.witt_vector_property_placeholder (h_witt_vector_prop_3 F₁ h_tich_coeff_bound h_poly_comb_heights_2) h_tich_coeff_bound)
    rw [hΛ] at h
    exact witt_vector_bound_monotone_nat valuation_filtration_witt_vectors.witt_vector_property_placeholder h (by omega)
  set matrix_inverse_pair := ((derivative g).map u_idempotent).eval
      (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with h_matrix_inverse
  have hI : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ ((N + 2 : ℕ) : ℝ) matrix_inverse_pair :=
    witt_vector_bound_monotone_nat valuation_filtration_witt_vectors.witt_vector_property_placeholder (integral_mul_witt_vector_approximation_2 valuation_filtration_witt_vectors.witt_vector_property_placeholder (h_witt_vector_prop_3 F₂ h_teichmuller_bound poly_comb_prop_heights)
        teichmuller_coeff_bound) (by omega)
  have hI0 : matrix_inverse_pair.coeff 0 = fun i => (e i)⁻¹ := by
    rw [h_matrix_inverse, WittVector.mul_coeff_zero, h_divides, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, h_u0_le_u]
    rw [v_eq_de i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (moller_character_formula i), one_mul]
  set witt_vector : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with h_witt_vector_def
  have hε0 : witt_vector.coeff 0 = e := by rw [h_witt_vector_def, WittVector.coeff_mk, he]
  have h_coeff_zero_7 : (((derivative g).map u_idempotent).eval witt_vector).coeff 0 = d := funext fun i => by
    rw [coeff_proj_eq, proj_commutes_with_eval_witt_vector_approximation_2, h_witt_vector_def, proj_mk_coeff, hd]
  have h_epsilon_bound : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ c₂ witt_vector := by
    refine hc₂ p K _ _ F₂ (g.map u_idempotent) witt_vector (e * u₀) nat_degree_bound_2
      (fun m => witt_vector_bound_monotone_nat valuation_filtration_witt_vectors.witt_vector_property_placeholder (h_deg F₂ poly_comb_prop_heights m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine proj_injective fun i => ?_
      rw [proj_commutes_with_eval_witt_vector_approximation_2, h_witt_vector_def, proj_mk_coeff, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, h_coeff_zero_7]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, h_u0_le_u]
      rw [v_eq_de i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (moller_character_formula i)]
    · rw [hε0]; exact witt_vector_bound_monotone_nat valuation_filtration_witt_vectors.witt_vector_property_placeholder h_teichmuller_bound (by norm_num)
    · rw [map_mul]; exact witt_vector_bound_monotone_nat valuation_filtration_witt_vectors.witt_vector_property_placeholder
          (integral_mul_witt_vector_approximation_2 valuation_filtration_witt_vectors.witt_vector_property_placeholder h_teichmuller_bound teichmuller_coeff_bound) (by norm_num)
  set modular_family_torsion : ζ → WittVector p (Fin N → Ω) :=
      fun w => WittVector.mk p fun j i => (Z i w).coeff j with h_is_hermitian
  have h_z_nonneg : ∀ w, (∑ j : Fin (M + 1), u_idempotent (x (b w j)) * matrix_inverse_pair ^ (j : ℕ)).coeff 0 = (modular_family_torsion w).coeff 0 :=
      fun w => by
    funext i
    rw [coeff_zero_of_sum_powers, hI0]
    simp only [h_is_hermitian, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (morphism_evaluation_at_points i w)
    simp only [map_mul, map_pow, map_sum, constant_coeff_eq_coeff_zero] at hz
    exact field_polynomial_division_identity _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ c₄ (modular_family_torsion w) := fun w => by
    have hA : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ (M * c₂ : ℕ) (witt_vector ^ M) := integral_pow_witt_vector_approximation_2
        valuation_filtration_witt_vectors.witt_vector_property_placeholder h_epsilon_bound M
    have hB : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), u_idempotent (x (b w j)) * witt_vector ^ (M - j))) :=
      integral_neg_witt_vector_approximation_2 valuation_filtration_witt_vectors.witt_vector_property_placeholder (integral_finset_sum_witt_vector_approximation_2 valuation_filtration_witt_vectors.witt_vector_property_placeholder _ _
          fun j _ => witt_vector_bound_monotone_nat valuation_filtration_witt_vectors.witt_vector_property_placeholder
        (integral_mul_witt_vector_approximation_2 valuation_filtration_witt_vectors.witt_vector_property_placeholder (poly_comb_prop_heights _) (integral_pow_witt_vector_approximation_2 valuation_filtration_witt_vectors.witt_vector_property_placeholder h_epsilon_bound (M -
            j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), u_idempotent (x (b w j)) * matrix_inverse_pair ^ (j : ℕ)) :=
      integral_finset_sum_witt_vector_approximation_2 valuation_filtration_witt_vectors.witt_vector_property_placeholder _ _ fun j _ => witt_vector_bound_monotone_nat valuation_filtration_witt_vectors.witt_vector_property_placeholder
        (integral_mul_witt_vector_approximation_2 valuation_filtration_witt_vectors.witt_vector_property_placeholder (poly_comb_prop_heights _) (integral_pow_witt_vector_approximation_2 valuation_filtration_witt_vectors.witt_vector_property_placeholder hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (witt_vector ^ M) * X + C
        (-(∑ j : Fin (M + 1), u_idempotent (x (b w j)) * witt_vector ^ (M - j))))
      (modular_family_torsion w) ((matrix_inverse_pair ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine integral_add_witt_vector_approximation_2 valuation_filtration_witt_vectors.witt_vector_property_placeholder ?_ ?_
      · split_ifs
        · exact witt_vector_bound_monotone_nat valuation_filtration_witt_vectors.witt_vector_property_placeholder hA ((Nat.le_add_left _ 1).trans
            (Nat.le_add_right _ _))
        · exact witt_vector_bound_zero _
      · split_ifs
        · exact witt_vector_bound_monotone_nat valuation_filtration_witt_vectors.witt_vector_property_placeholder hB (Nat.le_add_right _ _)
        · exact witt_vector_bound_zero _
    · refine proj_injective fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, h_witt_vector_def, h_is_hermitian, proj_mk_coeff,
          proj_const_map_id]
      rw [morphism_evaluation_at_points i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeff_zero_pow, coeff_zero_pow, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← h_z_nonneg w]
      exact witt_vector_bound_monotone_nat valuation_filtration_witt_vectors.witt_vector_property_placeholder (norm_teichmuller hΨ)
        (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact witt_vector_bound_monotone_nat valuation_filtration_witt_vectors.witt_vector_property_placeholder (norm_teichmuller (integral_pow_witt_vector_approximation_2
        valuation_filtration_witt_vectors.witt_vector_property_placeholder hI M))
          (Nat.le_add_left _ _)
  have h_ev_torsion_eq : ev K (fun _ : ζ => n) modular_family_torsion R = fun i => ev K _ (Z i) R := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ modular_family_torsion R) = ev K _ (Z i) R
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem :
      (fun i => ev K _ (Z i) R : Fin N → Ω) ∈ valuation_filtration_witt_vectors.witt_vector_weight_submodule p K n F₂
          ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (valuation_filtration_witt_vectors.witt_vector_property_placeholder p K n _ _ F₂).2.2.2.2.2.2.2 ζ modular_family_torsion c₄ k hZc
        (Submodule.mem_map_of_mem h_intro_var_17)
    rw [AlgHom.toLinearMap_apply, h_ev_torsion_eq] at h
    exact (valuation_filtration_witt_vectors.witt_vector_property_placeholder p K n _ _ F₂).1 (by push_cast; linarith) h
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := valuation_filtration_witt_vectors.inverse_teichmuller_submodule_bound_holds p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2)
      (c₄ * k + 1) hn hvu hv₁ _ hmem
  have h_coeff_exists : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, constant_coeff_eq_coeff_zero]
  have hfin := valuation_filtration_witt_vectors.witt_vector_transfer_valuation_filtration_witt_vectors x e hn h_coeff_exists nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have key : ∑ i, (valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i)
      R =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun i => ev K _ (Z i) R : Fin N → Ω) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul, coeff_zero_pow, boolean_component_weight]
  rw [key]
  exact hfin

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
