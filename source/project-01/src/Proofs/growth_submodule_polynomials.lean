import Proofs.witt_vector_truncation_ideal

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms perturbed_point)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open Fintype (card)

namespace growth_submodule_polynomial_bounds

variable {p : ℕ}

private def growth_submodule_growth_submodule_polynomial_bounds (m : ℕ) (κ K : Type) [Field K] {S η : Type} [CommRing S] [Algebra K S]
    (w : η → WittVector p S) (B α : ℝ) : Submodule K (computable_with_exp_bound S fun _ : κ => m + 1) where
  carrier := {f | ∀ I : spanning_communicator_condition fun _ : κ => m + 1,
    f.coeff I ∈ witt_filter_submodule p K (m + 1) w (α + B * (I.degree : ℝ))}
  add_mem' := fun ha hb I => by rw [AddMonoidAlgebra.coeff_add]; exact Submodule.add_mem _ (ha I) (hb I)
  zero_mem' := fun I => by rw [AddMonoidAlgebra.coeff_zero]; exact Submodule.zero_mem _
  smul_mem' := fun a f hf I => by rw [MvPolynomial.coeff_smul]; exact Submodule.smul_mem _ a (hf I)

section Slope
variable {m : ℕ} {κ K S η : Type} [Field K] [CommRing S] [Algebra K S] {w : η → WittVector p S}

private theorem growth_submodule_mem_iff {B α : ℝ} {f : computable_with_exp_bound S fun _ : κ => m + 1} :
    f ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B α ↔
      ∀ I : spanning_communicator_condition fun _ : κ => m + 1, f.coeff I ∈ witt_filter_submodule p K (m + 1) w (α + B * (I.degree : ℝ)) :=
  Iff.rfl

private theorem growth_submodule_monotone (hmono : Monotone (witt_filter_submodule p K (m + 1) w)) {B α α' : ℝ}
    (h : α ≤ α') {f : computable_with_exp_bound S fun _ : κ => m + 1} (hf : f ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B α) :
    f ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B α' := by
  rw [growth_submodule_mem_iff] at hf ⊢
  exact fun I => hmono (by linarith) (hf I)

private theorem growth_submodule_mul
    (hmul : ∀ a b y z, y ∈ witt_filter_submodule p K (m + 1) w a → z ∈ witt_filter_submodule p K (m + 1) w b →
      y * z ∈ witt_filter_submodule p K (m + 1) w (a + b))
    {B α β : ℝ} {f f' : computable_with_exp_bound S fun _ : κ => m + 1} (hf : f ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B α)
    (hf' : f' ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B β) : f * f' ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B (α + β) := by
  classical
  rw [growth_submodule_mem_iff] at hf hf' ⊢
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have h := hmul _ _ _ _ (hf q.1) (hf' q.2)
  have he : α + B * (q.1.degree : ℝ) + (β + B * (q.2.degree : ℝ)) =
      α + β + B * (I.degree : ℝ) := by
    rw [← hq, map_add]; push_cast; ring
  rwa [he] at h

private theorem growth_submodule_const {B α : ℝ} {s : S} (hs : s ∈ witt_filter_submodule p K (m + 1) w α) :
    (C s : computable_with_exp_bound S fun _ : κ => m + 1) ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B α := by
  classical
  rw [growth_submodule_mem_iff]
  intro I
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hs
  · exact Submodule.zero_mem _

private theorem growth_submodule_one (house_one_le_one_house_function_and_theta_polynomials : (1 : S) ∈ witt_filter_submodule p K (m + 1) w 0) (B : ℝ) :
    (1 : computable_with_exp_bound S fun _ : κ => m + 1) ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B 0 := by
  rw [← C_1]; exact growth_submodule_const house_one_le_one_house_function_and_theta_polynomials

private theorem growth_submodule_X (house_one_le_one_house_function_and_theta_polynomials : (1 : S) ∈ witt_filter_submodule p K (m + 1) w 0) (B : ℝ)
    (v : tree_node_tree_pullback_submodule fun _ : κ => m + 1) : (X v : computable_with_exp_bound S fun _ : κ => m + 1) ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B (-B) := by
  classical
  rw [growth_submodule_mem_iff]
  intro I
  rw [coeff_X]
  split_ifs with h
  · subst h; simpa using house_one_le_one_house_function_and_theta_polynomials
  · exact Submodule.zero_mem _

private theorem growth_submodule_pow (house_one_le_one_house_function_and_theta_polynomials : (1 : S) ∈ witt_filter_submodule p K (m + 1) w 0)
    (hmul : ∀ a b y z, y ∈ witt_filter_submodule p K (m + 1) w a → z ∈ witt_filter_submodule p K (m + 1) w b →
      y * z ∈ witt_filter_submodule p K (m + 1) w (a + b))
    {B α : ℝ} {f : computable_with_exp_bound S fun _ : κ => m + 1} (hf : f ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B α) (n : ℕ) :
    f ^ n ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B (n * α) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact growth_submodule_one house_one_le_one_house_function_and_theta_polynomials B
  | succ n ih =>
    rw [pow_succ]
    have e : ((n + 1 : ℕ) : ℝ) * α = n * α + α := by push_cast; ring
    rw [e]
    exact growth_submodule_mul hmul ih hf

private theorem growth_submodule_finprod (house_one_le_one_house_function_and_theta_polynomials : (1 : S) ∈ witt_filter_submodule p K (m + 1) w 0)
    (hmul : ∀ a b y z, y ∈ witt_filter_submodule p K (m + 1) w a → z ∈ witt_filter_submodule p K (m + 1) w b →
      y * z ∈ witt_filter_submodule p K (m + 1) w (a + b))
    {B : ℝ} {ι : Type} (s : Finset ι) (f : ι → computable_with_exp_bound S fun _ : κ => m + 1) (α : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B (α i)) :
    ∏ i ∈ s, f i ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B (∑ i ∈ s, α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact growth_submodule_one house_one_le_one_house_function_and_theta_polynomials B
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact growth_submodule_mul hmul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem growth_submodule_eval (hmono : Monotone (witt_filter_submodule p K (m + 1) w))
    (house_one_le_one_house_function_and_theta_polynomials : (1 : S) ∈ witt_filter_submodule p K (m + 1) w 0)
    (hmul : ∀ a b y z, y ∈ witt_filter_submodule p K (m + 1) w a → z ∈ witt_filter_submodule p K (m + 1) w b →
      y * z ∈ witt_filter_submodule p K (m + 1) w (a + b))
    {A ι : Type} [CommRing A] (h : A →+* computable_with_exp_bound S fun _ : κ => m + 1) (v : ι → computable_with_exp_bound S fun _ : κ => m + 1)
    (P : MvPolynomial ι A) {B γ β δ : ℝ}
    (hP : ∀ a, h (P.coeff a) ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B (γ * (a.degree : ℝ)))
    (ratio_le_sum_cross : ∀ i, v i ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B β) (hδ : ∀ a ∈ P.support, (γ + β) * (a.degree : ℝ) ≤ δ) :
    eval₂ h v P ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B δ := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have h1 := growth_submodule_finprod house_one_le_one_house_function_and_theta_polynomials hmul a.support (fun i => v i ^ a i) (fun i => (a i : ℝ) * β)
    fun i _ => growth_submodule_pow house_one_le_one_house_function_and_theta_polynomials hmul (ratio_le_sum_cross i) (a i)
  have h2 := growth_submodule_mul hmul (hP a) h1
  refine growth_submodule_monotone hmono ?_ h2
  have e : γ * (a.degree : ℝ) + ∑ i ∈ a.support, (a i : ℝ) * β = (γ + β) * (a.degree : ℝ) := by
    rw [← Finset.sum_mul, Finsupp.degree_apply, Nat.cast_sum]; ring
  rw [e]; exact hδ a ha

private theorem monotone_zero_const_coeff_membership (hmono : Monotone (witt_filter_submodule p K (m + 1) w)) {B α : ℝ}
    (hα : 0 ≤ α) {f : computable_with_exp_bound S fun _ : κ => m + 1} (hf : f ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w B α)
    (h0 : constantCoeff f = 0) : f ∈ growth_submodule_growth_submodule_polynomial_bounds m κ K w (B + α) 0 := by
  rw [growth_submodule_mem_iff] at hf ⊢
  intro I
  by_cases hI : I = 0
  · subst hI
    have hc : f.coeff 0 = 0 := by rw [← constantCoeff_eq]; exact h0
    rw [hc]; exact Submodule.zero_mem _
  · have h1 : (1 : ℝ) ≤ I.degree := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff I).1 hI)
    refine hmono ?_ (hf I)
    nlinarith
end Slope

private theorem total_degree_pderiv_le {ι R : Type} [CommRing R] (i : ι) (f : MvPolynomial ι R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  classical
  refine Finset.sup_le fun a ha => ?_
  rw [mem_support_iff, coeff_pderiv] at ha
  have h1 : a + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul ha)
  refine le_trans ?_ (le_totalDegree h1)
  show a.degree ≤ (a + Finsupp.single i 1).degree
  rw [map_add]; exact Nat.le_add_right _ _

private theorem total_degree_of_product_bounded {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) {k : ℕ} (hρ : ∀ i, (ρ i).totalDegree ≤ k) :
    (det_ratio_def ρ).totalDegree ≤ card ν * k := by
  rw [det_ratio_def, Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have H_product_rule : (∏ i, (Matrix.of fun i j => pderiv (Sum.inr j) (ρ i)) (π i) i).totalDegree ≤
      card ν * k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => (total_degree_pderiv_le _ _).trans (hρ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

private theorem degree_bounded_by_index [Fact p.Prime] {m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : spanning_communicator_condition fun _ : κ => m + 1) : 2 * I.degree ≤ index p m Γ I := by
  rw [index, Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have ratio_le_sum_cross : v.1.2 < m + 1 := v.2
  have hp1 : 1 ≤ p ^ v.1.2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have h2 : 2 ≤ p ^ v.1.2 * (Γ - 2 * v.1.2) :=
    le_trans (by omega) (Nat.mul_le_mul hp1 (le_refl (Γ - 2 * v.1.2)))
  rw [smul_eq_mul, mul_comm 2]
  exact Nat.mul_le_mul_left _ h2

private theorem support_degree_lower_bound_of_zero_const_coeff {m : ℕ} {κ S : Type} [CommRing S]
    {f : computable_with_exp_bound S fun _ : κ => m + 1} (hf : constantCoeff f = 0) (n : ℕ) :
    ∀ a ∈ (f ^ n).support, n ≤ a.degree := by
  classical
  induction n with
  | zero => intro a _; exact Nat.zero_le _
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mem_support_iff, ← constantCoeff_eq] at hc
      exact hc hf
    have h1 := ih b hb
    have h2 : 1 ≤ c.degree := Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff c).1 hc0)
    rw [map_add]; omega

private theorem polynomial_inequality (c k : ℕ) :
    k * c + ((c + k + 2) ^ 4 + (k * k + 1) * c) * k ≤ (c + k + 1) * (c + k + 2) ^ 5 := by
  have homomorphism_lift_via_surjection : k ≤ c + k + 2 := by omega
  have hcs : c ≤ c + k + 2 := by omega
  have hs1 : 1 ≤ c + k + 2 := by omega
  have h1 : k * c ≤ (c + k + 2) ^ 4 :=
    calc k * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul homomorphism_lift_via_surjection hcs
      _ = (c + k + 2) ^ 2 := by ring
      _ ≤ (c + k + 2) ^ 4 := Nat.pow_le_pow_right hs1 (by norm_num)
  have h2 : k * k * k ≤ (c + k + 2) ^ 4 :=
    calc k * k * k ≤ (c + k + 2) * (c + k + 2) * (c + k + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul homomorphism_lift_via_surjection homomorphism_lift_via_surjection) homomorphism_lift_via_surjection
      _ = (c + k + 2) ^ 3 := by ring
      _ ≤ (c + k + 2) ^ 4 := Nat.pow_le_pow_right hs1 (by norm_num)
  calc k * c + ((c + k + 2) ^ 4 + (k * k + 1) * c) * k
      = 2 * (k * c) + (c + k + 2) ^ 4 * k + k * k * k * c := by ring
    _ ≤ 2 * (c + k + 2) ^ 4 + (c + k + 2) ^ 4 * k + (c + k + 2) ^ 4 * c := by
        have h3 := Nat.mul_le_mul_right c h2
        omega
    _ = 1 * (c + k + 2) ^ 5 := by ring
    _ ≤ (c + k + 1) * (c + k + 2) ^ 5 := Nat.mul_le_mul_right _ (by omega)

private theorem constant_coeff_aeval_commute {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (witt_eval_hom_witt_vector_polynomial_idioms p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [witt_eval_hom_witt_vector_polynomial_idioms, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_X]

private theorem constant_coeff_eval2_of_zero_const_coeff_vars {A ι κ R : Type} [CommRing A] [CommRing R]
    (h : A →+* MvPolynomial κ R) (v : ι → MvPolynomial κ R) (ratio_le_sum_cross : ∀ i, constantCoeff (v i) = 0)
    (P : MvPolynomial ι A) : constantCoeff (eval₂ h v P) = constantCoeff (h (constantCoeff P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [ratio_le_sum_cross]

private theorem constant_coeff_algebra_map_witt_vector {m : ℕ} {κ K S : Type} [Field K] [CommRing S] [Algebra K S]
    (r : K) : constantCoeff (algebraMap K (computable_with_exp_bound S fun _ : κ => m + 1) r) = algebraMap K S r := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.constantCoeff_C]

private theorem geometric_series_identity_growth_submodule_polynomial_bounds {R : Type} [CommRing R] (u : R) (n : ℕ) :
    (1 + u) * ∑ i ∈ Finset.range n, (-u) ^ i = 1 - (-u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

end growth_submodule_polynomial_bounds

open growth_submodule_polynomial_bounds in
theorem main_implication_three_result : growth_submodule_polynomial_bounds := by
  intro sl_condition hSub p _ m Γ c k T E K S σ ν η _ _ _ _ _ _ _ _ ρ x g w hΓ hk hT hE hρ hx hu hg
  obtain ⟨hmono, house_one_le_one_house_function_and_theta_polynomials, hmul, -⟩ := sl_condition p K (m + 1) η S w
  obtain ⟨-, a', ha', left_kernel_witness⟩ := hu
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set e : ℝ := ((p : ℝ) ^ m)⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  have hpe : (p : ℝ) ^ m * e = 1 := mul_inv_cancel₀ (pow_ne_zero _ hp0.ne')
  have h_pos_zero_two : ∀ (r : ℕ) (b : WittVector p S), derivation_in_unit_ball p K (m + 1) w r b →
      b.coeff 0 ∈ witt_filter_submodule p K (m + 1) w (r * e) := by
    intro r b hb
    refine hmono (le_of_eq ?_) (hb 0 (Nat.succ_pos m))
    rw [he, zero_add, pow_one, pow_succ]
    field_simp
  set z := lift_witt_vector_element p m x g with hz
  set d : ℕ := (c + k + 2) ^ 4 with hd
  set edge_valuation_dichotomy := (witt_eval_hom_witt_vector_polynomial_idioms p K z (det_ratio_def ρ)).coeff 0 with h_z_nonneg
  set y : σ ⊕ ν → computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1 := fun l =>
    (eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S) (g l)).coeff 0 with hy
  have h_eval_vanishes : ∀ l, (z l).coeff 0 = C ((x l).coeff 0) + y l := by
    intro l
    simp only [hz, hy, lift_witt_vector_element, WittVector.add_coeff_zero, WittVector.map_coeff]
  have huni : ∀ i : σ ⊕ ν, (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0 =
      X ⟨(i, 0), Nat.succ_pos m⟩ := by
    intro i
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    rw [dif_pos (Nat.succ_pos m)]
  have hy0 : ∀ l, y l ∈ growth_submodule_growth_submodule_polynomial_bounds m (σ ⊕ ν) K w (d * e) 0 := by
    intro l
    have h1 : y l = eval₂ (WittVector.constantCoeff.comp (WittVector.map C))
        (fun i => (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0) (g l) := by
      simp only [hy, coe_eval₂Hom]
      rw [← WittVector.constantCoeff_apply, eval₂_comp_left]
      rfl
    rw [h1]
    refine growth_submodule_eval hmono house_one_le_one_house_function_and_theta_polynomials hmul _ _ _ (γ := d * e) (β := -(d * e)) (fun a => ?_)
      (fun i => ?_) (fun a _ => by simp)
    · rw [RingHom.comp_apply, WittVector.constantCoeff_apply, WittVector.map_coeff]
      refine growth_submodule_const (hmono (le_of_eq ?_) (h_pos_zero_two _ _ ((hg l).2.1 a)))
      push_cast; ring
    · rw [huni]; exact growth_submodule_X house_one_le_one_house_function_and_theta_polynomials _ _
  have hce : 0 ≤ (c : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) he0
  have h_y_witness_2 : ∀ l, y l = eval₂ (WittVector.constantCoeff.comp (WittVector.map C))
      (fun i => (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0) (g l) := by
    intro l
    simp only [hy, coe_eval₂Hom]
    rw [← WittVector.constantCoeff_apply, eval₂_comp_left]
    rfl
  have hyc : ∀ l, constantCoeff (y l) = 0 := by
    intro l
    have hg0 : constantCoeff (g l) = 0 := by
      have h1 := (hg l).1
      rwa [← constantCoeff_eq] at h1
    have h_log_height_nonneg_4 : ∀ i : σ ⊕ ν,
        constantCoeff ((teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0) = 0 := by
      intro i
      rw [huni]
      exact MvPolynomial.constantCoeff_X (R := S) _
    rw [h_y_witness_2 l, constant_coeff_eval2_of_zero_const_coeff_vars _ _ h_log_height_nonneg_4, hg0, map_zero, map_zero]
  set P0 : MvPolynomial (σ ⊕ ν) K :=
    (det_ratio_def ρ).map (WittVector.constantCoeff (p := p) (R := K)) with hP0
  have h_aeval_eq_10 : edge_valuation_dichotomy = aeval (fun l => (z l).coeff 0) P0 := (constant_coeff_aeval_commute z _).symm
  have hJx : (witt_eval_hom_witt_vector_polynomial_idioms p K x (det_ratio_def ρ)).coeff 0 = aeval (fun l => (x l).coeff 0) P0 :=
    (constant_coeff_aeval_commute x _).symm
  have ha0 : aeval (fun l => (x l).coeff 0) P0 * a'.coeff 0 = 1 := by
    have h1 := congrArg (fun b : WittVector p S => b.coeff 0) ha'
    simpa only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero, hJx] using h1
  have hZc : constantCoeff edge_valuation_dichotomy = aeval (fun l => (x l).coeff 0) P0 := by
    rw [h_aeval_eq_10, aeval_def, eval₂_comp_left, aeval_def]
    congr 1
    · exact RingHom.ext fun r => by rw [RingHom.comp_apply]; exact constant_coeff_algebra_map_witt_vector r
    · funext l
      simp only [Function.comp_apply, h_eval_vanishes, map_add, MvPolynomial.constantCoeff_C, hyc, add_zero]
  set u : computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1 := C (a'.coeff 0) * edge_valuation_dichotomy - 1 with h_u_exists_2
  have huc : constantCoeff u = 0 := by
    rw [h_u_exists_2, map_sub, map_mul, MvPolynomial.constantCoeff_C, hZc, map_one]
    linear_combination ha0
  have ratio_le_sum_cross : ∀ l, (z l).coeff 0 ∈ growth_submodule_growth_submodule_polynomial_bounds m (σ ⊕ ν) K w (d * e) (c * e) := by
    intro l
    rw [h_eval_vanishes]
    exact Submodule.add_mem _ (growth_submodule_const (h_pos_zero_two c (x l) (hx l)))
      (growth_submodule_monotone hmono hce (hy0 l))
  have h_coeff_bounded_3 : edge_valuation_dichotomy ∈ growth_submodule_growth_submodule_polynomial_bounds m (σ ⊕ ν) K w (d * e) (((k * k : ℕ) : ℝ) * (c * e)) := by
    rw [h_aeval_eq_10, aeval_def]
    refine growth_submodule_eval hmono house_one_le_one_house_function_and_theta_polynomials hmul _ _ _ (γ := 0) (β := c * e) (fun a => ?_) ratio_le_sum_cross
      (fun a ha => ?_)
    · rw [zero_mul, MvPolynomial.algebraMap_apply]
      refine growth_submodule_const ?_
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ house_one_le_one_house_function_and_theta_polynomials
    · have h2 : a.degree ≤ (det_ratio_def ρ).totalDegree := le_totalDegree (support_map_subset _ _ ha)
      have h3 := total_degree_of_product_bounded ρ hρ
      have h4 : card ν ≤ k := by
        have h5 := hk
        rw [Fintype.card_sum] at h5
        omega
      have h5 : a.degree ≤ k * k := h2.trans (h3.trans (Nat.mul_le_mul_right _ h4))
      have reduction_coordinate_height_dichotomy : (a.degree : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast h5
      rw [zero_add, mul_comm]
      exact mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy hce
  have hα : 0 ≤ (c : ℝ) * e + ((k * k : ℕ) : ℝ) * (c * e) :=
    add_nonneg hce (mul_nonneg (Nat.cast_nonneg _) hce)
  have hus : u ∈ growth_submodule_growth_submodule_polynomial_bounds m (σ ⊕ ν) K w (d * e) (c * e + ((k * k : ℕ) : ℝ) * (c * e)) :=
    Submodule.sub_mem _ (growth_submodule_mul hmul (growth_submodule_const (h_pos_zero_two c a' left_kernel_witness)) h_coeff_bounded_3)
      (growth_submodule_monotone hmono hα (growth_submodule_one house_one_le_one_house_function_and_theta_polynomials _))
  have zero_const_mem := monotone_zero_const_coeff_membership hmono hα hus huc
  set N := E * p ^ m with hN
  set W : computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1 :=
    C (a'.coeff 0) * ∑ n ∈ Finset.range (T + 1), (-u) ^ n with hW
  have hWs : W ∈ growth_submodule_growth_submodule_polynomial_bounds m (σ ⊕ ν) K w (d * e + (c * e + ((k * k : ℕ) : ℝ) * (c * e)))
      (c * e + 0) := by
    rw [hW]
    refine growth_submodule_mul hmul (growth_submodule_const (h_pos_zero_two c a' left_kernel_witness))
      (Submodule.sum_mem _ fun n _ => ?_)
    have h1 := growth_submodule_pow house_one_le_one_house_function_and_theta_polynomials hmul (Submodule.neg_mem _ zero_const_mem) n
    rwa [mul_zero] at h1
  refine ⟨W ^ N, fun I hI => ?_, ?_⟩
  · refine hmono ?_ (growth_submodule_pow house_one_le_one_house_function_and_theta_polynomials hmul hWs N I)
    have total_coeff_degree : I.degree ≤ k * p ^ m := by
      have h1 := (degree_bounded_by_index (p := p) hΓ I).trans (hI.trans hT)
      rw [mul_assoc] at h1
      exact Nat.le_of_mul_le_mul_left h1 (by norm_num)
    have h_deriv_degree_le : (I.degree : ℝ) * e ≤ k := by
      have h1 : (I.degree : ℝ) ≤ k * (p : ℝ) ^ m := by exact_mod_cast total_coeff_degree
      calc (I.degree : ℝ) * e ≤ k * (p : ℝ) ^ m * e := mul_le_mul_of_nonneg_right h1 he0
        _ = k := by rw [mul_assoc, hpe, mul_one]
    have key : (N : ℝ) * (c * e + 0) +
        (d * e + (c * e + ((k * k : ℕ) : ℝ) * (c * e))) * (I.degree : ℝ) =
        E * c + (d + (k * k + 1) * c) * ((I.degree : ℝ) * e) := by
      rw [hN]; push_cast
      linear_combination ((E : ℝ) * c) * hpe
    have hA : (E : ℝ) * c ≤ k * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hE)
      (Nat.cast_nonneg c)
    have hB : ((d : ℝ) + (k * k + 1) * c) * ((I.degree : ℝ) * e) ≤ (d + (k * k + 1) * c) * k :=
      mul_le_mul_of_nonneg_left h_deriv_degree_le (by positivity)
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : k * c + (d + (k * k + 1) * c) * k ≤ (c + k + 1) * (c + k + 2) ^ 5 := by
      rw [hd]; exact polynomial_inequality c k
    have hbd' : (k : ℝ) * c + ((d : ℝ) + (k * k + 1) * c) * k ≤
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    linarith [key, hA, hB, hbd']
  · have h_first_component_13 : C (a'.coeff 0) * edge_valuation_dichotomy = 1 + u := by rw [h_u_exists_2]; ring
    have H_product_rule : W ^ N * edge_valuation_dichotomy ^ N = (1 - (-u) ^ (T +  1)) ^ N := by
      rw [← mul_pow, hW, ← geometric_series_identity_growth_submodule_polynomial_bounds, ←                      h_first_component_13]; ring
    rw [H_product_rule]
    have hq : (-u) ^ (T + 1) ∈ ideal_of_index_lt p m                 Γ T (σ ⊕ ν) S := by
      show ∀ a ∈ ((-u) ^ (T + 1)).support, T < index p m Γ a
      intro a ha
      have h1 := support_degree_lower_bound_of_zero_const_coeff (by rw [map_neg, huc, neg_zero]) (T + 1) a ha
      have h2 := degree_bounded_by_index (p := p) hΓ a
      omega
    obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow (1 - (-u) ^ (T + 1)) 1 N
    rw [one_pow] at hr
    rw [hr, show (1 - (-u) ^ (T + 1) - 1 : computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1) = -(-u) ^ (T + 1) by ring]
    exact Ideal.mul_mem_right _ _ (neg_mem hq)

end bounded_height_framework_2.witt_vector_valuation_filtration
