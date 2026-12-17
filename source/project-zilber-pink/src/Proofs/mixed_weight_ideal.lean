module
public import Proofs.witt_vector_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices.mixed_weight_ideal_2
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.bounded_pole_structure bounded_height_framework.height_bound_implications.subalgebra_extension_existence bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.rational_point_def (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework.height_bound_implications.Core (matrix_system_scalar)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def weight_on_left_component (p m : ℕ) {κ : Type} (a : spanning_communicator_condition fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => finsupp_p_weight p m v.1.2) a

def weight_on_right_component (p m : ℕ) {μ ν : Type} (a : spanning_communicator_condition fun _ : μ ⊕ ν => m + 1) : ℕ :=
  Finsupp.weight
    (fun v : tree_node_tree_pullback_submodule fun _ : μ ⊕ ν => m + 1 => Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1) a

def mixed_weight_ideal (p m : ℕ) (μ ν Ω : Type) [Field Ω] (t d : ℕ) :
    Ideal (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : μ ⊕ ν => m + 1) where
  carrier := {P | ∀ a ∈ P.support, d ≤ weight_on_right_component p m a ∨ t ≤ weight_on_left_component p m a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    rcases hP a' ha' with h | h
    · left
      exact h.trans (by unfold weight_on_right_component; rw [map_add]; exact Nat.le_add_left _ _)
    · right
      exact h.trans (by unfold weight_on_left_component; rw [map_add]; exact Nat.le_add_left _ _)

def single_weight_ideal (p m : ℕ) (κ S : Type) [CommRing S] (t : ℕ) : Ideal (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1) where
  carrier := {P | weighted_homogeneous_support_condition p m t P}
  zero_mem' := by simp [weighted_homogeneous_support_condition]
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans (by rw [map_add]; exact Nat.le_add_left _ _)

def embed_left_mpoly {μ ν : Type} (v : tree_node_tree_pullback_submodule fun _ : μ => m + 1) : tree_node_tree_pullback_submodule fun _ : μ ⊕ ν => m + 1 :=
  ⟨(.inl v.1.1, v.1.2), v.2⟩

def aeval_right_weight_polynomial (p m : ℕ) (μ ν Ω : Type) [Field Ω] :
    (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : μ ⊕ ν => m + 1) →ₐ[Ω] Polynomial (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : μ ⊕ ν => m + 1) :=
  aeval fun v =>
    Polynomial.X ^ Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1 * Polynomial.C (X v)

def map_witt_vector_coefficients {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p Ω) :=
  Sum.elim 0 fun i => (ρ i).map (WittVector.map (algebraMap K Ω))


omit [Fact p.Prime] in
theorem mixed_weight_ideal_mem_iff {μ ν Ω : Type} [Field Ω] {t d : ℕ}
    {P : main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : μ ⊕ ν => m + 1} :
    P ∈ mixed_weight_ideal p m μ ν Ω t d ↔ ∀ a ∈ P.support, d ≤ weight_on_right_component p m a ∨ t ≤ weight_on_left_component p m a :=
  Iff.rfl

omit [Fact p.Prime] in
theorem mixed_weight_ideal_mul {μ ν Ω : Type} [Field Ω] {t d e : ℕ} {P P' : main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : μ ⊕ ν => m + 1}
    (hP : P ∈ mixed_weight_ideal p m μ ν Ω t d) (hP' : P' ∈ mixed_weight_ideal p m μ ν Ω t e) :
    P * P' ∈ mixed_weight_ideal p m μ ν Ω t (d + e) := by
  classical
  rw [mixed_weight_ideal_mem_iff] at hP hP' ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
  have hr : weight_on_right_component p m (b + c) = weight_on_right_component p m b + weight_on_right_component p m c := by
    simp only [weight_on_right_component, map_add]
  have hl : weight_on_left_component p m (b + c) = weight_on_left_component p m b + weight_on_left_component p m c := by
    simp only [weight_on_left_component, map_add]
  rcases hP b hb with h1 | h1 <;> rcases hP' c hc with h2 | h2 <;>
    first | (left; omega) | (right; omega)

omit [Fact p.Prime] in
theorem mixed_weight_ideal_zero_contains_all {μ ν Ω : Type} [Field Ω] {t : ℕ} (P : main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : μ ⊕ ν => m + 1) :
    P ∈ mixed_weight_ideal p m μ ν Ω t 0 :=
  mixed_weight_ideal_mem_iff.mpr fun _ _ => Or.inl (Nat.zero_le _)

omit [Fact p.Prime] in
theorem mixed_weight_ideal_monotone {μ ν Ω : Type} [Field Ω] {t d d' : ℕ} (h : d' ≤ d) :
    mixed_weight_ideal p m μ ν Ω t d ≤ mixed_weight_ideal p m μ ν Ω t d' := by
  intro P hP
  rw [mixed_weight_ideal_mem_iff] at hP ⊢
  intro a ha
  rcases hP a ha with h1 | h1
  · exact Or.inl (h.trans h1)
  · exact Or.inr h1

omit [Fact p.Prime] in
theorem witt_poly_sum_inr_decomp {μ ν : Type} [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    (a : spanning_communicator_condition fun _ : μ ⊕ ν => m + 1) : weight_on_right_component p m a = ∑ k, iterated_power_tower_bounded_height_finiteness p a (.inr k) := by
  simp only [weight_on_right_component, iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases v with ⟨⟨l | k, j⟩, hj⟩
  · simp
  · simp

omit [Fact p.Prime] in
theorem witt_poly_power_degree {μ ν Ω : Type} [Field Ω] {t d : ℕ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : μ ⊕ ν => m + 1}
    (h : P ∈ mixed_weight_ideal p m μ ν Ω t d) (e : ℕ) : P ^ e ∈ mixed_weight_ideal p m μ ν Ω t (e * d) := by
  induction e with
  | zero => simpa using mixed_weight_ideal_zero_contains_all (p := p) (t := t) (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : μ ⊕ ν => m + 1)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mixed_weight_ideal_mul ih h

omit [Fact p.Prime] in
theorem witt_poly_prod_membership {μ ν ν' Ω : Type} [Field Ω] {t : ℕ}
    (g : (tree_node_tree_pullback_submodule fun _ : ν' => m + 1) → main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ mixed_weight_ideal p m μ ν Ω t (p ^ u.1.2)) (a : spanning_communicator_condition fun _ : ν' => m + 1) :
    a.prod (fun u e => g u ^ e) ∈ mixed_weight_ideal p m μ ν Ω t (a.sum fun u e => e * p ^ u.1.2) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction a.support using Finset.induction_on with
  | empty => simpa using mixed_weight_ideal_zero_contains_all (p := p) (t := t) (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : μ ⊕ ν => m + 1)
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu]
    exact mixed_weight_ideal_mul (witt_poly_power_degree (hg u) _) ih

theorem aeval_witt_poly_bound {K μ ν ν' Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t θ : ℕ}
    (g : (tree_node_tree_pullback_submodule fun _ : ν' => m + 1) → main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ mixed_weight_ideal p m μ ν Ω t (p ^ u.1.2))
    {P : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ν' => m + 1} (hP : P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν' => m + 1) K 1 θ) :
    aeval g P ∈ mixed_weight_ideal p m μ ν Ω t (θ * p ^ m) := by
  classical
  unfold weight_ge_submodule_graded_ideal_witt_constructions_2 at hP
  rw [mem_restrictSupport_iff] at hP
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [aeval_monomial]
  refine Ideal.mul_mem_left _ _ (mixed_weight_ideal_monotone ?_ (witt_poly_prod_membership g hg a))
  have total_coeff_degree : (θ : ℝ) ≤ degree_2 p (1 : ν' → ℝ) a := hP (Finset.mem_coe.2 ha)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : degree_2 p (1 : ν' → ℝ) a * (p : ℝ) ^ m = ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_pow, dvd_map, Pi.one_apply, one_mul, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
    ring
  have h2 : (θ : ℝ) * (p : ℝ) ^ m ≤ ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    rw [← key]; exact mul_le_mul_of_nonneg_right total_coeff_degree (by positivity)
  exact_mod_cast h2


theorem eval2_perturbation_in_ideal_mixed_weight_ideal {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B) (a h : ι → B)
    (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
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

theorem witt_vector_add_zero_prefix {S : Type} [CommRing S] (a b : WittVector p S) (j : ℕ)
    (h : ∀ r ≤ j, a.coeff r = 0) : (a + b).coeff j = b.coeff j := by
  have ha : WittVector.truncate (j + 1) a = 0 := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
    exact h i (Nat.lt_succ_iff.mp i.2)
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (map_add (WittVector.truncate (p := p) (R := S) (j + 1)) a b)
  rw [ha, zero_add, WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  exact this

theorem eval2_witt_coeff_agreement {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : triplet_structure p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

theorem ev_witt_map_coeff_commute {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : triplet_structure p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => m + 1) K) f).coeff j) =
      (witt_eval_hom_witt_vector_polynomial_idioms p K x f).coeff j := by
  set φ := entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have is_unit_preserved_under_ring_map : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((witt_eval_hom_witt_vector_polynomial_idioms p K (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (witt_eval_hom_witt_vector_polynomial_idioms p K (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [bounded_height_framework.height_bound_implications.rational_point_def.witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom]
  rw [eval₂_comp_left, is_unit_preserved_under_ring_map]
  refine eval2_witt_coeff_agreement _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift,
    WittVector.coeff_mk]
  split
  · rw [hφ, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev]
    exact MvPolynomial.aeval_X _ _
  · omega


omit [Fact p.Prime] in
theorem witt_inclusion_injective {μ ν : Type} : Function.Injective (embed_left_mpoly (m := m) (μ := μ) (ν := ν)) := by
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [embed_left_mpoly, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

omit [Fact p.Prime] in
theorem witt_poly_rename_preserves {μ ν S : Type} [CommRing S] {t : ℕ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : μ => m + 1}
    (h : weighted_homogeneous_support_condition p m t P) : weighted_homogeneous_support_condition p m t (rename (embed_left_mpoly (m := m) (ν := ν)) P) := by
  classical
  intro a ha
  rw [support_rename_of_injective witt_inclusion_injective, Finset.mem_image] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have := h b hb
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simpa [Finsupp.weight_apply, embed_left_mpoly] using this

theorem jacobian_block_embedding {ι μ ν S : Type} [CommRing S] [Fintype μ] [Fintype ν] (x : triplet_structure p ι S)
    (J : ι → μ → S) (x₀ : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : μ => m + 1)) (h : diophantine_height_bounds p m x J x₀) :
    diophantine_height_bounds p m x (fun l => Sum.elim (J l) (0 : ν → S))
      fun l => WittVector.map (rename (embed_left_mpoly (m := m) (ν := ν))).toRingHom (x₀ l) := by
  intro v
  have boolean_component_weight := witt_poly_rename_preserves (ν := ν) (h v)
  have hC : WittVector.map (C : S →+* main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : μ ⊕ ν => m + 1) (x v.1.1) =
      WittVector.map (rename (embed_left_mpoly (m := m) (ν := ν))).toRingHom
        (WittVector.map C (x v.1.1)) := by
    ext n; simp [WittVector.map_coeff]
  rw [hC, ← map_sub, WittVector.map_coeff]
  convert boolean_component_weight using 1
  rw [map_sub]
  congr 1
  simp only [linear_combination_of_evaluations, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, C_0,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_mul, Finset.sum_const_zero,
    add_zero, aeval_eq_bind₁, bind₁_X_right, map_sum, map_mul, map_pow, algHom_C, algebraMap_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact (rename_X (R := S) (embed_left_mpoly (m := m) (ν := ν))
    (⟨(k, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
theorem frobenius_map_X {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) :
    linear_combination_of_evaluations p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
  unfold linear_combination_of_evaluations
  exact aeval_X _ _

theorem witt_decomposition_additive (h_reg_cond : wit_jacobian_composition) {ι κ S : Type} [CommRing S] [CharP S p] [Finite ι]
    [Fintype κ] (x : triplet_structure p ι S) (J₀ J₁ : ι → κ → S) (x₁ y : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1))
    (h₁ : diophantine_height_bounds p m x J₀ x₁) (h₂ : diophantine_height_bounds p m 0 J₁ y) : diophantine_height_bounds p m x (J₀ + J₁) (x₁ + y) := by
  classical
  have := Fintype.ofFinite ι
  have hz : diophantine_height_bounds p m (Sum.elim x 0) (Sum.elim J₀ J₁) (Sum.elim x₁ y) := by
    rintro ⟨⟨l | l, j⟩, hj⟩
    · have := h₁ ⟨(l, j), hj⟩
      erw [frobenius_map_X] at this ⊢
      simpa using this
    · have := h₂ ⟨(l, j), hj⟩
      erw [frobenius_map_X] at this ⊢
      simpa using this
  have h := (h_reg_cond p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim J₀ J₁)).2 _ hz ι
    (fun l => X (.inl l) + X (.inr l))
  have e1 : (fun i => eval (Sum.elim x 0)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x := by
    funext i; simp
  have e2 : (fun i k => ∑ l, (eval (Sum.elim x 0) (pderiv l
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S)))).coeff 0 *
        Sum.elim J₀ J₁ l k) = J₀ + J₁ := by
    funext i k
    have hc : ∀ a : ι,
        (if i = a then (1 : WittVector p S) else 0).coeff 0 = if i = a then 1 else 0 :=
      fun a => by split_ifs <;> simp
    simp [pderiv_X, Pi.single_apply, Fintype.sum_sum_type, hc]
  have g_inverse_lipschitz : (fun i => eval₂ (WittVector.map C) (Sum.elim x₁ y)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x₁ + y := by
    funext i; simp
  rw [e1, e2, g_inverse_lipschitz] at h
  exact h

theorem constant_coeff_witt_map_eq {K ι κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype κ]
    (x : triplet_structure p ι Ω) (J : ι → κ → Ω) (x' : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1)) (h : diophantine_height_bounds p m x J x')
    (f : MvPolynomial ι (WittVector p K)) :
    constantCoeff ((witt_eval_hom_witt_vector_polynomial_idioms p K x' f).coeff 0) = (witt_eval_hom_witt_vector_polynomial_idioms p K x f).coeff 0 := by
  have h0 : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
    intro l
    have hA := h ⟨(l, 0), Nat.succ_pos m⟩
    have hc : constantCoeff ((x' l - WittVector.map C (x l)).coeff 0 -
        linear_combination_of_evaluations p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) = 0 := by
      by_contra kernel_nonzero
      have := hA 0 (by rw [mem_support_iff, ← constantCoeff_eq]; exact kernel_nonzero)
      simp at this
    have hs : ∀ a b : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1),
        (a - b).coeff 0 = a.coeff 0 - b.coeff 0 := fun a b => by
      simpa [WittVector.constantCoeff_apply] using map_sub WittVector.constantCoeff a b
    erw [frobenius_map_X] at hc
    rw [hs] at hc
    simp only [WittVector.map_coeff, pow_zero, pow_one, map_sub, constantCoeff_C, map_sum,
      map_mul] at hc
    rw [Finset.sum_eq_zero (fun k _ => by erw [constantCoeff_X]; exact mul_zero _)] at hc
    rw [sub_zero] at hc
    exact sub_eq_zero.mp hc
  have is_unit_preserved_under_ring_map : (WittVector.map (p := p) (constantCoeff : (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1) →+* Ω)).comp
      (WittVector.map (algebraMap K (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1))) =
        WittVector.map (p := p) (algebraMap K Ω) := by
    ext a n
    simp [WittVector.map_coeff]
  calc constantCoeff ((witt_eval_hom_witt_vector_polynomial_idioms p K x' f).coeff 0)
      = (WittVector.map (p := p) (constantCoeff : (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1) →+* Ω)
          (witt_eval_hom_witt_vector_polynomial_idioms p K x' f)).coeff 0 := by
        rw [WittVector.map_coeff]
    _ = (eval₂ (WittVector.map (algebraMap K Ω))
          (fun l => WittVector.map constantCoeff (x' l)) f).coeff 0 := by
        simp only [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom]
        rw [eval₂_comp_left, is_unit_preserved_under_ring_map]
        rfl
    _ = (witt_eval_hom_witt_vector_polynomial_idioms p K x f).coeff 0 := by
        simp only [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom]
        refine eval2_witt_coeff_agreement _ _ _ _ 0 fun l r hr => ?_
        obtain rfl := Nat.le_zero.mp hr
        rw [WittVector.map_coeff, h0]

end bounded_height_framework.V.four_distinct_indices.mixed_weight_ideal_2
