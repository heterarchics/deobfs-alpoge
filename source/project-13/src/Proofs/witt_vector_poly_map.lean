import Proofs.witt_vector_filtration_poly
import Proofs.witt_vector_truncation_valuation

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private def map_coeffs_via_linear {K A σ : Type} [Field K] [CommRing A] [Algebra K A] (L : A →ₗ[K] K)
    (G : MvPolynomial σ A) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L L.map_zero G.coeff)

private theorem map_coeffs_coeff_lemma {K A σ : Type} [Field K] [CommRing A] [Algebra K A]
    (L : A →ₗ[K] K) (G : MvPolynomial σ A) (b : σ →₀ ℕ) :
    (map_coeffs_via_linear L G).coeff b = L (G.coeff b) := rfl

private theorem aeval_commutes_with_linear_map_witt_vector_valuation_filtration_3 {K A σ τ : Type} [Field K] [CommRing A] [Algebra K A]
    (q : σ → MvPolynomial τ ℤ) (L : A →ₗ[K] K) (G : MvPolynomial σ A) (c : τ →₀ ℕ) :
    (aeval (fun v => map (Int.castRingHom K) (q v))
        (map_coeffs_via_linear L G)).coeff c =
      L ((aeval (fun v => map (Int.castRingHom A) (q v)) G).coeff c) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial γ g =>
    have hs : map_coeffs_via_linear L (monomial γ g) = monomial γ (L g) := by
      ext b
      rw [map_coeffs_coeff_lemma, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hp : ∀ (R : Type) [CommRing R],
        (γ.prod fun i k => (map (Int.castRingHom R) (q i)) ^ k) =
          map (Int.castRingHom R) (γ.prod fun i k => q i ^ k) := by
      intro R _
      simp [map_finsuppProd]
    rw [hs, aeval_monomial, aeval_monomial, hp K, hp A, algebraMap_eq, algebraMap_eq,
      coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, eq_intCast, eq_intCast, mul_comm g,
      ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add f g hf hg =>
    have hs : map_coeffs_via_linear L (f + g) = map_coeffs_via_linear L f + map_coeffs_via_linear L g := by
      ext b
      simp only [map_coeffs_coeff_lemma, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    rw [hs, map_add, map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, map_add]

private theorem witt_vector_addition_map_compat {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (l : ι) :
    (a l : WittVector p (computable_with_exp_bound R fun _ : ι => m + 1)) + teichm_ller_lift p (fun _ : ι => m + 1) R l =
      WittVector.map (MvPolynomial.map (Int.castRingHom R))
        ((a l : WittVector p (computable_with_exp_bound ℤ fun _ : ι => m + 1)) + teichm_ller_lift p (fun _ : ι => m + 1) ℤ l) := by
  rw [map_add, map_natCast]
  congr 1
  refine WittVector.ext fun n => ?_
  simp only [teichm_ller_lift, Order.lt_add_one_iff, WittVector.coeff_mk, WittVector.map_coeff]
  split_ifs
  · exact (map_X _ _).symm
  · simp

private def witt_vector_coeff_extract {ι : Type} (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) : computable_with_exp_bound ℤ fun _ : ι => m + 1 :=
  ((a v.1.1 : WittVector p (computable_with_exp_bound ℤ fun _ : ι => m + 1)) + teichm_ller_lift p (fun _ : ι => m + 1) ℤ v.1.1).coeff
    v.1.2

private theorem witt_vector_eval_as_aeval {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (G : computable_with_exp_bound R fun _ : ι => m + 1) :
    ev R _ (fun l => (a l : WittVector p (computable_with_exp_bound R fun _ : ι => m + 1)) + teichm_ller_lift p _ R l) G =
      aeval (fun v => map (Int.castRingHom R) (witt_vector_coeff_extract p m a v)) G := by
  simp only [ev, witt_vector_addition_map_compat (R := R), WittVector.map_coeff]
  rfl

theorem coefficients_in_submodule_criterion_instance : coefficients_in_submodule_criterion := by
  intro h_intro_var_2 h_vanishing_criterion p _ m B d K A ι _ _ _ _ _ Z G hB hd ideal_restriction_norm_bound h_intro_var_19 γ
  by_contra hγ
  obtain ⟨L, hL, morphism_evaluation_at_points⟩ := Z.exists_dual_map_eq_bot_of_notMem hγ inferInstance
  have h_intro_7 : ∀ z ∈ Z, L z = 0 := fun z hz => by
    have : L z ∈ Z.map L := Submodule.mem_map_of_mem hz
    rwa [morphism_evaluation_at_points, Submodule.mem_bot] at this
  let f : computable_with_exp_bound K fun _ : ι => m + 1 := map_coeffs_via_linear L G
  have hcoeff : ∀ b, f.coeff b = L (G.coeff b) := map_coeffs_coeff_lemma L G
  have key := h_intro_var_2 h_vanishing_criterion p m B d K ι f hB hd ?_ ?_
  · exact hL (by rw [← hcoeff, key]; simp)
  · intro b hb
    apply ideal_restriction_norm_bound
    intro h_in_span_2
    exact (mem_support_iff.mp hb) (by rw [hcoeff, h_intro_7 _ h_in_span_2])
  · intro a ha c hc
    apply h_intro_var_19 a ha c
    intro h_intro_10
    rw [mem_support_iff, witt_vector_eval_as_aeval, aeval_commutes_with_linear_map_witt_vector_valuation_filtration_3, ← witt_vector_eval_as_aeval] at hc
    exact hc (h_intro_7 _ h_intro_10)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

private lemma coeff_product_in_witt_image {p : ℕ} {m : ℕ} {K S η : Type} [Field K]
    [CommRing S] [Algebra K S] (x : η → WittVector p S) (γ : grid_index_type fun _ : η => m + 1) :
    γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) ∈
      witt_vector_weight_submodule p K (m + 1) x (degree_2 p (1 : η → ℝ) γ) := by
  refine ⟨monomial γ (1 : K), ?_, ?_⟩
  · change monomial γ (1 : K) ∈ restrictSupport K _
    rw [mem_restrictSupport_iff]
    intro a ha
    have : a = γ := by simpa using support_monomial_subset ha
    simp only [Set.mem_ofPred_eq, this, le_refl]
  · simp [ev, aeval_monomial]

private lemma eval_expansion_as_sum {p : ℕ} {m : ℕ} {S η : Type} [CommRing S]
    (x : η → WittVector p S) (F : computable_with_exp_bound S fun _ : η => m + 1) :
    ev S _ x F = ∑ γ ∈ F.support, F.coeff γ * γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [ev, aeval_monomial]
  rfl

theorem evaluation_in_ideal_product_assertion : evaluation_in_ideal_product := by
  intro hL p _ m c d K S ι κ η _ _ _ _ ν w 𝔅 k G hν hG total_coeff_degree
  obtain ⟨hmono, -, hmul, -, -, -, -, hsub⟩ := hL p K (m + 1) η S w
  set y : ι × κ → WittVector p S := fun q => ν q.1 q.2
  set z : ι → WittVector p S := fun l => ν l k
  rw [eval_expansion_as_sum]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  rw [coeff_map]
  change ev S _ y (G.coeff γ) * _ ∈ _
  rw [eval_expansion_as_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun b hb => ?_
  have corollary_Q : (G.coeff γ).coeff b ≠ 0 := mem_support_iff.mp hb
  have hB : (G.coeff γ).coeff b ∈ 𝔅 := hG γ b
  have h1 := hsub (ι × κ) y c _ (fun q => hν q.1 q.2) (coeff_product_in_witt_image (K := K) y b)
  have h2 := hsub ι z c _ (fun l => hν l k) (coeff_product_in_witt_image (K := K) z γ)
  have h3 := hmul _ _ _ _ h1 h2
  have hle : (c : ℝ) * degree_2 p (1 : ι × κ → ℝ) b + c * degree_2 p (1 : ι → ℝ) γ ≤ ((c * d : ℕ) : ℝ) := by
    have := total_coeff_degree γ b corollary_Q
    rw [← mul_add]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
  rw [mul_assoc]
  exact Submodule.mul_mem_mul hB (hmono hle h3)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

theorem five_hypotheses_implication_chain_witt_vector_valuation_filtration_3 : existence_of_good_polynomial_pair → coefficient_membership_submodule_witt_vector_valuation_filtration_3_3 → coefficient_membership_ideal_product_witt_vector_valuation_filtration_3_3 →
    extended_coefficient_membership_witt_vector_valuation_filtration_3_3 → vanishing_under_unit_condition_witt_vector_valuation_filtration_3_3 → extended_coefficient_membership_witt_vector_valuation_filtration_3_4 := by
  intro hC hL hO hR bounded_analytic p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x v A w 𝔅 I hΓ hk hρ hQ
    h_homogeneous_in_set hxv hu h_last_component_2 hI hA
  by_cases main_approximation_existence_e7_padic_matrix_and_dense_action : k < t
  · obtain ⟨a', ha', -⟩ := hu.2
    have h_log_height_nonneg_2 := bounded_analytic p m t k K S σ ν ρ Q x main_approximation_existence_e7_padic_matrix_and_dense_action h_homogeneous_in_set (IsUnit.of_mul_eq_one _ ha')
    subst h_log_height_nonneg_2
    have h0 : edge_point p m x v (0 : witt_mv_polynomial K (m + 1) (σ ⊕ ν)) = 0 := by simp [edge_point]
    rw [h0, MvPolynomial.coeff_zero]
    exact Submodule.zero_mem _
  · have t_le_k : t ≤ k := Nat.le_of_not_lt main_approximation_existence_e7_padic_matrix_and_dense_action
    have hcard : card (σ ⊕ ν) ≤ k := by omega
    have hk' : m + Γ + card (σ ⊕ ν) ≤ k := by omega
    have hT : (θ + k + 1) * p ^ m ≤ 2 * k * p ^ m := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨g, hg⟩ := hC p m c k ((θ + k + 1) * p ^ m) K S σ ν η ρ x w hcard hρ
      (fun l => (hxv l).1) hu
    refine hR p m Γ θ t k c K S σ ν κ η ρ Q x g v A w 𝔅 I hΓ hk t_le_k hρ hQ hxv hg
      (fun I' hI' => hL p m Γ θ c k _ K S σ ν η ρ Q x g w 𝔅 I' hΓ hk hQ (fun l => (hxv l).1) hg
        h_last_component_2 hI')
      (fun I' hI' h_const_apply => hO p m Γ t c k _ K S σ ν η ρ Q x g w I' hΓ hk' hT hρ hQ h_homogeneous_in_set
        (fun l => (hxv l).1) hu hg hI' h_const_apply) hI hA

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom perturbed_point)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

namespace witt_vector_bounded_coefficients

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem eval2_perturbation_in_ideal_mixed_weight_ideal {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B)
    (a h : ι → B) (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))

private theorem witt_vector_coefficient_decomposition_witt_vector_bounded_coefficients {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (i : ν) :
    witt_vector_eval_hom p K (lift_witt_vector_element p m x g) (ρ i) = WittVector.map C (witt_vector_eval_hom p K x (ρ i)) +
      eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S)
        (aeval g (substituted_polynomial_map p ρ x (.inr i))) := by
  set φ := eval₂Hom (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1))
    (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S) with hφ
  have key : ∀ P : MvPolynomial (σ ⊕ ν) (WittVector p K),
      witt_vector_eval_hom p K (lift_witt_vector_element p m x g) P = φ (aeval g (aeval (fun l => C (x l) + X l)
        (MvPolynomial.map (WittVector.map (algebraMap K S)) P))) := by
    intro P
    have h := congrArg (fun f => f P) (MvPolynomial.ringHom_ext
      (f := witt_vector_eval_hom p K (lift_witt_vector_element p m x g))
      (g := φ.comp ((aeval g).toRingHom.comp ((aeval (fun l => C (x l) + X l)).toRingHom.comp
        (MvPolynomial.map (WittVector.map (algebraMap K S)))))) ?_ ?_)
    · exact h
    · intro a
      simp only [bounded_height_framework.height_bound_implications.shift_invariance_bounds.witt_vector_eval_hom, coe_eval₂Hom, eval₂_C, RingHom.coe_comp,
        Function.comp_apply, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
        algebraMap_eq, hφ]
      refine WittVector.ext fun n => ?_
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    · intro l
      simp only [bounded_height_framework.height_bound_implications.shift_invariance_bounds.witt_vector_eval_hom, coe_eval₂Hom, eval₂_X, RingHom.coe_comp,
        Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
        map_add, aeval_C, algebraMap_eq, hφ, lift_witt_vector_element]
      rw [eval₂_add, eval₂_C]
  rw [key]
  simp only [substituted_polynomial_map, Sum.elim_inr, map_sub, aeval_C, algebraMap_eq, hφ, coe_eval₂Hom,
    eval₂_C]
  abel

private theorem single_variable_coeff_at_other_monomial {ι R : Type} [CommSemiring R] (i : ι) (I : ι →₀ ℕ)
    (h : Finsupp.single i 1 ≠ I) : (X i : MvPolynomial ι R).coeff I = 0 := by
  classical
  rw [MvPolynomial.coeff_X']
  exact if_neg h

private theorem weight_single_eq {ι : Type} (ω : ι → ℤ) (s : ι) :
    Finsupp.weight ω (Finsupp.single s (1 : ℕ)) = ω s := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp

private def witt_vector_bounded_coefficients_2 (p m : ℕ) (Γ T : ℕ) {κ S : Type} [CommRing S]
    (a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ ideal_of_index_lt p m Γ T κ S

private theorem evaluation_preserves_property (hSub : matrix_proportionality) {Γ T : ℕ} {K S κ : Type} [Field K]
    [CharP K p] [CommRing S] [Algebra K S] (hΓ : 2 * m + 2 ≤ Γ)
    (D : MvPolynomial κ (WittVector p S)) (hD : ∀ a ∈ D.support, T < a.degree) :
    witt_vector_bounded_coefficients_2 p m Γ T (eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : κ => m + 1) S) D) := by
  classical
  set Φ : ℤ → Submodule K S := fun n => if 0 ≤ n then ⊤ else ⊥ with hΦ
  set ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ := fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2) with hω
  have hmono : Monotone Φ := by
    intro a b hab
    simp only [hΦ]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  have h1 : (1 : S) ∈ Φ 0 := by simp [hΦ]
  have hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    simp only [hΦ]
    split_ifs with ha hb hab <;> simp_all <;> omega
  obtain ⟨bound_add_diophantine_approximation_bounds_7, H_product_rule, -⟩ := hSub p m K S κ Φ ω hmono h1 hmul
  let topologically_generates : ℤ → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1) → Prop := fun γ a => ∀ j ≤ m, ∀ I,
    (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
  have hmem : ∀ {n : ℤ} {s : S}, 0 ≤ n → s ∈ Φ n := fun hn => by simp [hΦ, hn]
  have generates_monotone : ∀ γ γ' a, γ' ≤ γ → topologically_generates γ a → topologically_generates γ' a := by
    intro γ γ' a h ha j hj I
    refine hmono ?_ (ha j hj I)
    have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
    have := mul_le_mul_of_nonneg_left (show γ' - 2 * (j : ℤ) ≤ γ - 2 * j by linarith) hp
    linarith
  have hC : ∀ c : WittVector p S, topologically_generates 0 (WittVector.map C c) := by
    intro c j hj I
    rw [WittVector.map_coeff, coeff_C]
    split_ifs with h
    · subst h
      apply hmem
      have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      have hj0 : (0 : ℤ) ≤ j := by positivity
      rw [map_zero]
      nlinarith
    · exact Submodule.zero_mem _
  have hU : ∀ l, topologically_generates Γ (teichm_ller_lift p (fun _ : κ => m + 1) S l) := by
    intro l j hj I
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    split_ifs with hjm
    · by_cases h : Finsupp.single (⟨(l, j), hjm⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) 1 = I
      · subst h
        apply hmem
        exact sub_nonneg.mpr (weight_single_eq ω _).ge
      · have h0 : (X (⟨(l, j), hjm⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) : computable_with_exp_bound S fun _ : κ => m + 1).coeff
            I = 0 := by
          exact single_variable_coeff_at_other_monomial _ _ h
        erw [h0]
        exact Submodule.zero_mem _
    · simp
  have house_pow_le_pow_house : ∀ γ a (n : ℕ), topologically_generates γ a → topologically_generates ((n : ℤ) * γ) (a ^ n) := by
    intro γ a n ha
    induction n with
    | zero => simpa using hC 1
    | succ n ih =>
      rw [pow_succ]
      have e : ((n + 1 : ℕ) : ℤ) * γ = (n : ℤ) * γ + γ := by push_cast; ring
      rw [e]
      exact H_product_rule _ _ _ _ ih ha
  have h_nat_degree_bound : ∀ (a : κ →₀ ℕ) (s : WittVector p S), topologically_generates ((a.degree : ℤ) * Γ)
      (eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : κ => m + 1) S) (monomial a s)) := by
    intro a s
    rw [coe_eval₂Hom, eval₂_monomial]
    have topologically_generates_sum : ∀ t : Finset κ, topologically_generates (((∑ l ∈ t, a l : ℕ) : ℤ) * Γ)
        (∏ l ∈ t, teichm_ller_lift p (fun _ : κ => m + 1) S l ^ a l) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using hC 1
      | insert l t hl ih =>
        rw [Finset.prod_insert hl, Finset.sum_insert hl]
        have e : (((a l + ∑ i ∈ t, a i : ℕ) : ℤ) * Γ) =
            (a l : ℤ) * Γ + ((∑ i ∈ t, a i : ℕ) : ℤ) * Γ := by push_cast; ring
        rw [e]
        exact H_product_rule _ _ _ _ (house_pow_le_pow_house _ _ (a l) (hU l)) ih
    have := H_product_rule _ _ _ _ (hC s) (topologically_generates_sum a.support)
    rw [zero_add] at this
    exact this
  have cubic_diophantine_bound_for_helper_fn : topologically_generates (((T + 1 : ℕ) : ℤ) * Γ)
      (eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : κ => m + 1) S) D) := by
    rw [D.as_sum, map_sum]
    refine Finset.sum_induction _ (topologically_generates (((T + 1 : ℕ) : ℤ) * Γ))
        (fun a b ha hb => (bound_add_diophantine_approximation_bounds_7 _ _ _ ha hb).1)
      ?_ ?_
    · intro j hj I
      simp
    · intro a ha
      refine generates_monotone _ _ _ ?_ (h_nat_degree_bound a _)
      have := hD a ha
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
  intro j hj I hI
  have h_mem_iff_mul_eq_zero := cubic_diophantine_bound_for_helper_fn j hj I
  have kernel_nonzero := mem_support_iff.mp hI
  have hnn : 0 ≤ Finsupp.weight ω I - p ^ j * (((T + 1 : ℕ) : ℤ) * Γ - 2 * j) := by
    by_contra hneg
    have hbot : Φ (Finsupp.weight ω I - p ^ j * (((T + 1 : ℕ) : ℤ) * Γ - 2 * j)) = ⊥ := by
      simp only [hΦ, hneg, ite_false]
    rw [hbot, Submodule.mem_bot] at h_mem_iff_mul_eq_zero
    exact kernel_nonzero h_mem_iff_mul_eq_zero
  have hidx : ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight ω I := by
    simp only [index, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, hω]
    refine Finset.sum_congr rfl fun v _ => ?_
    have boolean_component_weight : v.1.2 < m + 1 := v.2
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
    one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_step_infimum : (2 * m + 2 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  have hj' : (j : ℤ) ≤ m := by exact_mod_cast hj
  have valuation_subring_integral_2 : (0 : ℤ) ≤ T := by positivity
  have hX : (T : ℤ) + 1 ≤ ((T + 1 : ℕ) : ℤ) * Γ - 2 * j := by push_cast; nlinarith
  have hpX := mul_le_mul_of_nonneg_right hpj
      (show (0 : ℤ) ≤ ((T + 1 : ℕ) : ℤ) * Γ - 2 * j by linarith)
  have : (T : ℤ) < index p m Γ I := by rw [hidx]; linarith
  exact_mod_cast this

private theorem add_bounded_coefficient_preservation {Γ T : ℕ} {κ S : Type} [CommRing S]
    (a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) (hb : witt_vector_bounded_coefficients_2 p m Γ T b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j ∈ ideal_of_index_lt p m Γ T κ S := by
  set b' : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1) :=
    WittVector.mk p fun i => if i ≤ m then b.coeff i else 0 with hb'
  have pred_trace : (a + b).coeff j = (a + b').coeff j := by
    have h1 : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) b' := by
      refine TruncatedWittVector.ext fun i => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, hb', WittVector.coeff_mk]
      simp [show (i : ℕ) ≤ m by omega]
    have h2 : WittVector.truncate (j + 1) (a + b) = WittVector.truncate (j + 1) (a + b') := by
      rw [map_add, map_add, h1]
    have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) h2
    simpa only [WittVector.coeff_truncate] using this
  have h0 : a.coeff j = (a + 0).coeff j := by rw [add_zero]
  rw [pred_trace, h0, WittVector.add_coeff, WittVector.add_coeff]
  have hf : Function.uncurry ![a.coeff, b'.coeff] =
      Function.uncurry ![a.coeff, (0 : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)).coeff] +
        fun q : Fin 2 × ℕ => if q.1 = 1 then b'.coeff q.2 else 0 := by
    funext ⟨k, i⟩
    fin_cases k <;> simp
  simp only [WittVector.peval, aeval_def]
  rw [hf]
  refine eval2_perturbation_in_ideal_mixed_weight_ideal _ _ _ _ (fun q => ?_) _
  split_ifs
  · simp only [hb', WittVector.coeff_mk]
    split_ifs with h
    · exact hb _ h
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
private theorem ev_diff_in_ideal {Γ T : ℕ} {K S κ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (a b : tree_lift_data p ν (computable_with_exp_bound S fun _ : κ => m + 1))
    (h : ∀ i, ∀ j ≤ m, (a i).coeff j - (b i).coeff j ∈ ideal_of_index_lt p m Γ T κ S)
    (M : witt_mv_polynomial K (m + 1) ν) :
    ev K _ a M - ev K _ b M ∈ ideal_of_index_lt p m Γ T κ S := by
  have hab : (fun v : tree_node_tree_pullback_submodule fun _ : ν => m + 1 => (a v.1.1).coeff v.1.2) =
      (fun v => (b v.1.1).coeff v.1.2) + fun v =>
          (a v.1.1).coeff v.1.2 - (b v.1.1).coeff v.1.2 := by
    funext v; simp
  have key := eval2_perturbation_in_ideal_mixed_weight_ideal (algebraMap K (computable_with_exp_bound S fun _ : κ => m + 1))
    (fun v : tree_node_tree_pullback_submodule fun _ : ν => m + 1 => (b v.1.1).coeff v.1.2)
    (fun v => (a v.1.1).coeff v.1.2 - (b v.1.1).coeff v.1.2) (ideal_of_index_lt p m Γ T κ S)
    (fun v => h _ _ (Nat.lt_succ_iff.mp v.2)) M
  rw [← hab] at key
  simpa only [ev, aeval_def] using key

end witt_vector_bounded_coefficients

open witt_vector_bounded_coefficients in
theorem witt_vector_module_main_implication : witt_vector_bounded_coefficients := by
  intro hSub p _ m Γ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x g w M hΓ hg
  refine ev_diff_in_ideal _ _ (fun i j hj => ?_) M
  obtain ⟨-, -, hgi, -⟩ := hg (Sum.inr i)
  have hD := evaluation_preserves_property (p := p) (K := K) (m := m) (Γ := Γ) (T := T) (κ := σ ⊕ ν) (S := S)
    hSub hΓ _ hgi
  have he : witt_vector_eval_hom p K (lift_witt_vector_element p m x g) (ρ i) =
      (WittVector.map C (witt_vector_eval_hom p K x (ρ i)) + teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) +
        eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S)
          (aeval g (substituted_polynomial_map p ρ x (.inr i)) - X (.inr i)) := by
    rw [witt_vector_coefficient_decomposition_witt_vector_bounded_coefficients, map_sub]
    simp only [coe_eval₂Hom, eval₂_X]
    ring
  rw [he]
  exact add_bounded_coefficient_preservation _ _ hD hj

end bounded_height_framework.witt_vector_valuation_filtration

end
