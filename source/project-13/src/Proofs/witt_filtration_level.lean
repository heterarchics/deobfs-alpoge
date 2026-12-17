import Proofs.witt_vector_filtration_3
import Proofs.witt_vector_truncation_2

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.witt_filtration_ideal_properties
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

section step_finite_decomposition
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]

def filtration_by_level (L : ℤ) (n : ℤ) (U : ℕ) : Submodule K S :=
  if L * U ≤ n then ⊤ else ⊥

private theorem mem_filtration_iff_coeff {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S} {n : ℤ}
    {f : computable_with_exp_bound S fun _ : μ => m + 1} :
    f ∈ graded_ring_from_filtration p m Ψ n ↔
      ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : μ => m + 1 => p ^ v.1.2) d) :=
  Iff.rfl

theorem filtration_is_admissible_witt_filtration_ideal_properties (p m : ℕ) (L : ℤ) :
    filtration_structure_witt_filtration_ideal_properties (graded_ring_from_filtration (μ := μ) p m (filtration_by_level (K := K) (S := S) L)) := by
  refine mv_poly_filtration_is_admissible (fun U a b hab => ?_) ?_ (fun a b U U' => ?_)
  · unfold filtration_by_level
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · exact bot_le
    · exact le_rfl
  · simp [filtration_by_level]
  · unfold filtration_by_level
    split_ifs with h1 h2 h3 <;> simp_all
    push_cast
    linarith

theorem constant_in_filtered_subring {p m : ℕ} {L n : ℤ} (hn : 0 ≤ n) (s : S) :
    (C s : computable_with_exp_bound S fun _ : μ => m + 1) ∈ graded_ring_from_filtration p m (filtration_by_level (K := K) L) n := by
  classical
  rw [mem_filtration_iff_coeff]
  intro d
  rw [coeff_C]
  split_ifs with h
  · subst h
    simp [filtration_by_level, hn]
  · exact zero_mem _

theorem variable_in_filtered_subring_zero {p m : ℕ} {L n : ℤ} (v : tree_node_tree_pullback_submodule fun _ : μ => m + 1)
    (hn : L * p ^ v.1.2 ≤ n) :
    (X v : computable_with_exp_bound S fun _ : μ => m + 1) ∈ graded_ring_from_filtration p m (filtration_by_level (K := K) L) n := by
  classical
  rw [mem_filtration_iff_coeff]
  intro d
  rw [coeff_X']
  split_ifs with h
  · subst h
    simp [filtration_by_level, Finsupp.weight_single, hn]
  · exact zero_mem _
end step_finite_decomposition

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

def weighted_exponent_on_subset (A : Finset κ) (L : ℤ) (v : tree_node_tree_pullback_submodule fun _ : κ => m + 1) : ℤ :=
  if v.1.1 ∈ A then L * p ^ v.1.2 else 0

theorem weight_of_weighted_exponent (A : Finset κ) (L : ℤ) (I : grid_index_type fun _ : κ => m + 1) :
    Finsupp.weight (weighted_exponent_on_subset (p := p) A L) I = L * ∑ a ∈ A, (level_weight p I a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, level_weight, Nat.cast_sum, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [weighted_exponent_on_subset, Nat.cast_mul, Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, mul_ite,
    mul_zero]
  rw [Finset.sum_ite_eq, nsmul_eq_mul]
  split_ifs <;> ring

theorem filtration_map_witt_vector {R : Type} [CommRing R] {L : ℤ} {A : Finset κ}
    (f : R →+* truncated_witt_vector_type m S ν κ A) (hf : ∀ r, ∃ s : S, f r = C (C s)) (y : WittVector p R) :
    witt_vector_filtration_condition_witt_filtration_ideal_properties p m (graded_ring_from_filtration (μ := ν × A) p m (filtration_by_level (K := K) L)) (weighted_exponent_on_subset (p := p) A L) 0
      (WittVector.map f y) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff]
  obtain ⟨s, hs⟩ := hf (y.coeff j)
  rw [hs, coeff_C]
  split_ifs with h
  · subst h
    refine constant_in_filtered_subring ?_ s
    simp only [map_zero, zero_sub]
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    linarith
  · exact zero_mem _

theorem filtration_of_substitution (hSub : matrix_proportionality) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : tree_lift_data p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) {L : ℤ}
    (hL : 0 ≤ L) (l : σ ⊕ ν) :
    witt_vector_filtration_condition_witt_filtration_ideal_properties p m (graded_ring_from_filtration (μ := ν × A) p m (filtration_by_level (K := K) L)) (weighted_exponent_on_subset (p := p) A L) 0
      (witt_jacobian_correction ρ x v A l) := by
  have hΦ := filtration_is_admissible_witt_filtration_ideal_properties (K := K) (S := S) (μ := ν × A) p m L
  have witt_vector_additive : ∀ {a b : WittVector p (truncated_witt_vector_type m S ν κ A)},
      witt_vector_filtration_condition_witt_filtration_ideal_properties p m (graded_ring_from_filtration (μ := ν × A) p m (filtration_by_level (K := K) L)) (weighted_exponent_on_subset (p := p) A L) 0 a →
      witt_vector_filtration_condition_witt_filtration_ideal_properties p m (graded_ring_from_filtration (μ := ν × A) p m (filtration_by_level (K := K) L)) (weighted_exponent_on_subset (p := p) A L) 0 b →
      witt_vector_filtration_condition_witt_filtration_ideal_properties p m (graded_ring_from_filtration (μ := ν × A) p m (filtration_by_level (K := K) L)) (weighted_exponent_on_subset (p := p) A L) 0
        (a * b) := fun ha hb => by
    have := witt_vector_filtration_condition_witt_filtration_ideal_properties.mul hSub hΦ ha hb
    rwa [zero_add] at this
  have hK : ∀ b : WittVector p K, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (graded_ring_from_filtration (μ := ν × A) p m (filtration_by_level (K := K) L))
      (weighted_exponent_on_subset (p := p) A L) 0 (WittVector.map (algebraMap K (truncated_witt_vector_type m S ν κ A)) b) :=
    filtration_map_witt_vector _ fun r => ⟨algebraMap K S r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hS : ∀ s : WittVector p S, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (graded_ring_from_filtration (μ := ν × A) p m (filtration_by_level (K := K) L))
      (weighted_exponent_on_subset (p := p) A L) 0 (WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) s) :=
    filtration_map_witt_vector _ fun r => ⟨r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hu : ∀ a : κ, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (graded_ring_from_filtration (μ := ν × A) p m (filtration_by_level (K := K) L))
      (weighted_exponent_on_subset (p := p) A L) 0 (teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound S fun _ : ν × A => m + 1) a) :=
    fun a => witt_vector_filtration_condition_witt_filtration_ideal_properties.teichm_ller_lift hΦ a fun j hj => by
      have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j * L := by positivity
      simp only [weighted_exponent_on_subset]
      split_ifs <;> nlinarith
  have hfr : ∀ l, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (graded_ring_from_filtration (μ := ν × A) p m (filtration_by_level (K := K) L))
      (weighted_exponent_on_subset (p := p) A L) 0 (matrix_column_witt_sum (m := m) v A l) := fun l =>
    witt_vector_filtration_condition_witt_filtration_ideal_properties.finsum_x hSub hΦ _ _ fun a _ => witt_vector_additive (hS _) (hu a)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ z : σ ⊕ ν → WittVector p (truncated_witt_vector_type m S ν κ A),
      (∀ l, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (graded_ring_from_filtration (μ := ν × A) p m (filtration_by_level (K := K) L)) (weighted_exponent_on_subset (p := p) A L) 0
        (z l)) → ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K),
      witt_vector_filtration_condition_witt_filtration_ideal_properties p m (graded_ring_from_filtration (μ := ν × A) p m (filtration_by_level (K := K) L)) (weighted_exponent_on_subset (p := p) A L) 0
        (eval₂ (WittVector.map (algebraMap K (truncated_witt_vector_type m S ν κ A))) z F) :=
    fun z hz F => witt_vector_filtration_condition_witt_filtration_ideal_properties.eval hSub hΦ _ z hK hz F
  have hx : ∀ l, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (graded_ring_from_filtration (μ := ν × A) p m (filtration_by_level (K := K) L))
      (weighted_exponent_on_subset (p := p) A L) 0 (WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) (x l)) :=
    fun l => hS _
  cases l with
  | inl s => exact hfr _
  | inr i =>
    have hT : ∀ a : A, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (graded_ring_from_filtration (μ := ν × A) p m (filtration_by_level (K := K) L))
        (weighted_exponent_on_subset (p := p) A L) (-L)
        (WittVector.map C (witt_vector_truncation_2 (m := m) ρ x v A (i, a))) := fun a =>
      witt_vector_filtration_condition_witt_filtration_ideal_properties.witt_vector_coeff_bound _ fun j hj => by
        simp only [witt_vector_truncation_2, WittVector.coeff_mk, dif_pos (show j < m + 1 by omega)]
        refine variable_in_filtered_subring_zero _ ?_
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        nlinarith
    have h_u_leq_abs_a : ∀ a : A, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (graded_ring_from_filtration (μ := ν × A) p m (filtration_by_level (K := K) L))
        (weighted_exponent_on_subset (p := p) A L) L
        (teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound S fun _ : ν × A => m + 1) a) := fun a =>
      witt_vector_filtration_condition_witt_filtration_ideal_properties.teichm_ller_lift hΦ (a : κ) fun j hj => by
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        simp only [weighted_exponent_on_subset, if_pos a.2]
        nlinarith
    show witt_vector_filtration_condition_witt_filtration_ideal_properties _ _ _ _ _ (_ + _ + _)
    refine (witt_vector_filtration_condition_witt_filtration_ideal_properties.add hSub hΦ (witt_vector_filtration_condition_witt_filtration_ideal_properties.add hSub hΦ ?_ ?_).1 ?_).1
    · exact witt_vector_filtration_condition_witt_filtration_ideal_properties.sub_2 hSub hΦ (witt_vector_filtration_condition_witt_filtration_ideal_properties.sub_2 hSub hΦ (homogeneous_form_eval_diophantine_approximation_main_2 _ (fun l => (witt_vector_filtration_condition_witt_filtration_ideal_properties.add hSub hΦ (hx l) (hfr l)).1) _)
        (homogeneous_form_eval_diophantine_approximation_main_2 _ hx _)) (witt_vector_filtration_condition_witt_filtration_ideal_properties.finsum_x hSub hΦ _ _ fun l _ => witt_vector_additive (homogeneous_form_eval_diophantine_approximation_main_2 _ hx _) (hfr l))
    · exact witt_vector_filtration_condition_witt_filtration_ideal_properties.finsum_x hSub hΦ _ _ fun a _ =>
        witt_vector_additive (witt_vector_filtration_condition_witt_filtration_ideal_properties.finsum_x hSub hΦ _ _ fun l _ => witt_vector_additive (homogeneous_form_eval_diophantine_approximation_main_2 _ hx _) (hS _)) (hu a)
    · refine witt_vector_filtration_condition_witt_filtration_ideal_properties.finsum_x hSub hΦ _ _ fun a _ => ?_
      have := witt_vector_filtration_condition_witt_filtration_ideal_properties.mul hSub hΦ (hT a) (h_u_leq_abs_a a)
      rwa [neg_add_cancel] at this

theorem weight_bound_coefficient (hSub : matrix_proportionality)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : grid_index_type fun _ : σ ⊕ ν => m + 1)
    (I : grid_index_type fun _ : κ => m + 1) (d : grid_index_type fun _ : ν × A => m + 1)
    (h : ((ev (computable_with_exp_bound S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (witt_jacobian_correction ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : ν × A => m + 1 => p ^ q.1.2) d ≤ ∑ a ∈ A, level_weight p I a := by
  set E : ℤ := Finsupp.weight (fun w : tree_node_tree_pullback_submodule fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * (2 * w.1.2)) I'
    with hE
  have h_e_eq_zero : 0 ≤ E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have h_k_exists : Finsupp.weight (fun w : tree_node_tree_pullback_submodule fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * ((fun _ => (0 : ℤ)) w.1.1 - 2 * w.1.2)) I' = -E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hΦ := filtration_is_admissible_witt_filtration_ideal_properties (K := K) (S := S) (μ := ν × A) p m (E + 1)
  have hmem := witt_vector_filtration_condition_witt_filtration_ideal_properties.coeff_of_eval_in_filter hSub hΦ (fun _ => (0 : ℤ)) (witt_jacobian_correction ρ x v A)
    (filtration_of_substitution hSub ρ x v A (by linarith)) I' I
  rw [mem_filtration_iff_coeff] at hmem
  have hd := hmem d
  rw [h_k_exists, weight_of_weighted_exponent] at hd
  unfold filtration_by_level at hd
  split_ifs at hd with hc
  · have hT : (0 : ℤ) ≤ ∑ a ∈ A, (level_weight p I a : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    have key : ((Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : ν × A => m + 1 => p ^ q.1.2) d  : ℕ) : ℤ) ≤
        ∑ a ∈ A, (level_weight p I a : ℤ) := by
      by_contra hlt
      push_neg at hlt
      have h1 : ∑ a ∈ A, (level_weight p I a : ℤ) + 1 ≤
          ((Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : ν × A => m + 1 => p ^ q.1.2) d : ℕ) : ℤ) := by
        omega
      nlinarith
    exact_mod_cast key
  · exact absurd (by simpa using hd) h
end Frame

end bounded_height_framework.witt_vector_valuation_filtration.witt_filtration_ideal_properties

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.witt_filtration_ideal_properties
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

private theorem partial_derivative_preserves_total_degree {ι R : Type} [CommRing R] (i : ι) (f : MvPolynomial ι R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  classical
  refine Finset.sup_le fun a ha => ?_
  rw [mem_support_iff, coeff_pderiv] at ha
  have h1 : a + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul ha)
  refine le_trans ?_ (le_totalDegree h1)
  show a.degree ≤ (a + Finsupp.single i 1).degree
  rw [map_add]; exact Nat.le_add_right _ _

section Span
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η μ : Type} [CommRing S] [Algebra K S]

def witt_coefficient_submodule (w : η → WittVector p S) (c : ℕ) : ℤ → Submodule K (computable_with_exp_bound S fun _ : μ => m + 1) :=
  graded_ring_from_filtration p m fun n _ => witt_vector_weight_submodule p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)

variable {p m K}

theorem witt_coefficient_submodule_membership {w : η → WittVector p S} {c : ℕ} {n : ℤ} {f : computable_with_exp_bound S fun _ : μ => m + 1} :
    f ∈ witt_coefficient_submodule p m K w c n ↔ ∀ d, f.coeff d ∈ witt_vector_weight_submodule p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m) :=
  Iff.rfl

theorem witt_submodule_is_ideal [CharP K p] (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (c : ℕ) :
    filtration_structure_witt_filtration_ideal_properties (witt_coefficient_submodule p m K (μ := μ) w c) := by
  obtain ⟨hmono, h1, hmul, -⟩ := sl_condition p K (m + 1) η S w
  refine mv_poly_filtration_is_admissible (fun U a b hab => hmono ?_) ?_ (fun a b U U' => ?_)
  · have : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  · simpa using h1
  · rw [Submodule.mul_le]
    intro y hy z hz
    have := hmul _ _ y z hy hz
    convert this using 2
    push_cast
    ring

theorem constant_witt_vector_in_submodule {w : η → WittVector p S} {c : ℕ} {n : ℤ} {s : S}
    (hs : s ∈ witt_vector_weight_submodule p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)) :
    (C s : computable_with_exp_bound S fun _ : μ => m + 1) ∈ witt_coefficient_submodule p m K w c n := by
  classical
  rw [witt_coefficient_submodule_membership]
  intro d
  rw [coeff_C]
  split_ifs
  · exact hs
  · exact zero_mem _

theorem monomial_membership [CharP K p] (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {w : η → WittVector p S} {c : ℕ} {n : ℤ}
    (hn : 0 ≤ n) (v : tree_node_tree_pullback_submodule fun _ : μ => m + 1) :
        (X v : computable_with_exp_bound S fun _ : μ => m + 1) ∈ witt_coefficient_submodule p m K w c n := by
  classical
  obtain ⟨hmono, h1, -⟩ := sl_condition p K (m + 1) η S w
  rw [witt_coefficient_submodule_membership]
  intro d
  rw [coeff_X']
  split_ifs
  · refine hmono ?_ h1
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  · exact zero_mem _
end Span

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ] {η : Type}

theorem witt_vector_map_preserves_filtration (w : η → WittVector p S) (c : ℕ) (A : Finset κ) {R : Type} [CommRing R]
    (f : R →+* truncated_witt_vector_type m S ν κ A) (g : R → S) (hf : ∀ r, f r = C (C (g r))) {γ : ℤ}
    (y : WittVector p R) (hy : ∀ j ≤ m, g (y.coeff j) ∈
      witt_vector_weight_submodule p K (m + 1) w ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - γ)) / (p : ℝ) ^ m)) :
    witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 γ (WittVector.map f y) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, hf, coeff_C]
  split_ifs with h
  · subst h
    refine constant_witt_vector_in_submodule ?_
    convert hy j hj using 3
    simp only [map_zero, zero_sub]
    push_cast
    ring
  · exact zero_mem _

theorem witt_coefficient_bound_for_frobenius (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (ha : coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c a) {j : ℕ} (hj : j ≤ m) :
    a.coeff j ∈ witt_vector_weight_submodule p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m) := by
  obtain ⟨hmono, -⟩ := sl_condition p K (m + 1) η S w
  refine hmono ?_ (ha j (Nat.lt_succ_of_le hj))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = c * p ^ j * p ^ m * p * 1 := by ring
    _ ≤ c * p ^ j * p ^ m * p * (2 * j + 1) := by gcongr; linarith
    _ = c * (p ^ j * (2 * j - ((-1 : ℤ) : ℝ))) * p ^ (m + 1) := by push_cast; ring

theorem coeff_in_filtered_submodule (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (hSub : matrix_proportionality) {η : Type}
    (w : η → WittVector p S) {c k : ℕ}
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : grid_index_type fun _ : σ ⊕ ν => m + 1)
    (I : grid_index_type fun _ : κ => m + 1) (d : grid_index_type fun _ : ν × A => m + 1)
    (hk : m + 2 ≤ k) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hx : ∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (x l) ∧ ∀ a, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (v l a))
    (hI : Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' ≤ k * p ^ m) :
    ((ev (computable_with_exp_bound S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (witt_jacobian_correction ρ x v A)
      (monomial I' 1)).coeff I).coeff d ∈ witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 4 : ℕ) := by
  classical
  have hΦ : filtration_structure_witt_filtration_ideal_properties (witt_coefficient_submodule p m K (μ := ν × A) w c) := witt_submodule_is_ideal sl_condition w c
  obtain ⟨hmono, h1, -⟩ := sl_condition p K (m + 1) η S w
  have h_witt_vector_prop_3 : ∀ {γ γ' δ : ℤ} {a b : WittVector p (truncated_witt_vector_type m S ν κ A)}, δ ≤ γ + γ' →
      witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 γ a →
      witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 γ' b →
      witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 δ (a * b) :=
    fun h ha hb => witt_vector_filtration_condition_witt_filtration_ideal_properties.mono hΦ h (witt_vector_filtration_condition_witt_filtration_ideal_properties.mul hSub hΦ ha hb)
  have hK : ∀ b : WittVector p K, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 0
      (WittVector.map (algebraMap K (truncated_witt_vector_type m S ν κ A)) b) := fun b =>
    witt_vector_map_preserves_filtration w c A _ (algebraMap K S) (fun r => by simp [MvPolynomial.algebraMap_apply]) b
      fun j _ => by
        refine hmono ?_ (by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ h1)
        simp only [Int.cast_zero, sub_zero]
        positivity
  have hS : ∀ s : WittVector p S, (∀ j ≤ m, s.coeff j ∈ witt_vector_weight_submodule p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m)) →
      witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 (-1)
        (WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) s) := fun s hs =>
    witt_vector_map_preserves_filtration w c A _ id (fun r => by simp [MvPolynomial.algebraMap_apply]) s hs
  have hX : ∀ l, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) (x l)) := fun l =>
    hS _ fun j hj => witt_coefficient_bound_for_frobenius sl_condition (hx l).1 hj
  have hV : ∀ l a, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) (v l a)) := fun l a =>
    hS _ fun j hj => witt_coefficient_bound_for_frobenius sl_condition ((hx l).2 a) hj
  have hu : ∀ a : κ, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 0
      (teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound S fun _ : ν × A => m + 1) a) := fun a =>
    witt_vector_filtration_condition_witt_filtration_ideal_properties.teichm_ller_lift hΦ a fun j _ => by
      change (p : ℤ) ^ j * ((0 : ℤ) - 2 * j) ≤ 0
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hT : ∀ q, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 0
      (WittVector.map C (witt_vector_truncation_2 (m := m) ρ x v A q)) := fun q =>
    witt_vector_filtration_condition_witt_filtration_ideal_properties.witt_vector_coeff_bound (κ := κ) (ω := 0) _ fun j hj => by
      rw [witt_vector_truncation_2, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj)]
      refine monomial_membership sl_condition ?_ _
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hfr : ∀ l, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 (-1) (matrix_column_witt_sum (m := m) v A l) :=
    fun l => witt_vector_filtration_condition_witt_filtration_ideal_properties.finsum_x hSub hΦ _ _ fun a _ => h_witt_vector_prop_3 (by norm_num) (hV l a) (hu a)
  have hE : ∀ z : σ ⊕ ν → WittVector p (truncated_witt_vector_type m S ν κ A),
      (∀ l, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 (-1) (z l)) →
      ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K), F.totalDegree ≤ k →
      witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 (-(k : ℤ))
        (eval₂ (WittVector.map (algebraMap K (truncated_witt_vector_type m S ν κ A))) z F) :=
    fun z hz F hF => witt_vector_filtration_condition_witt_filtration_ideal_properties.eval_preserves_filtration_degree hSub hΦ _ z hK hz F hF
  have hsum : ∀ l, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) (x l) + matrix_column_witt_sum (m := m) v A l) :=
    fun l => (witt_vector_filtration_condition_witt_filtration_ideal_properties.add hSub hΦ (hX l) (hfr l)).1
  have existence_special_eigenvector : ∀ l, witt_vector_filtration_condition_witt_filtration_ideal_properties p m (witt_coefficient_submodule p m K (μ := ν × A) w c) 0 (-((k : ℤ) + 1))
      (witt_jacobian_correction ρ x v A l) := by
    intro l
    cases l with
    | inl s =>
      simp only [witt_jacobian_correction, Sum.elim_inl]
      exact witt_vector_filtration_condition_witt_filtration_ideal_properties.mono hΦ (by linarith) (hfr (.inl s))
    | inr i =>
      simp only [witt_jacobian_correction, Sum.elim_inr]
      refine (witt_vector_filtration_condition_witt_filtration_ideal_properties.add hSub hΦ (witt_vector_filtration_condition_witt_filtration_ideal_properties.add hSub hΦ (witt_vector_filtration_condition_witt_filtration_ideal_properties.sub_2 hSub hΦ (witt_vector_filtration_condition_witt_filtration_ideal_properties.sub_2 hSub hΦ ?_ ?_) ?_) ?_).1 ?_).1
      · exact witt_vector_filtration_condition_witt_filtration_ideal_properties.mono hΦ (by linarith) (hE _ hsum _ (hρ i))
      · exact witt_vector_filtration_condition_witt_filtration_ideal_properties.mono hΦ (by linarith) (hE _ hX _ (hρ i))
      · exact witt_vector_filtration_condition_witt_filtration_ideal_properties.finsum_x hSub hΦ _ _ fun l _ =>
          h_witt_vector_prop_3 (by linarith) (hE _ hX _ ((partial_derivative_preserves_total_degree _ _).trans (hρ i))) (hfr l)
      · exact witt_vector_filtration_condition_witt_filtration_ideal_properties.finsum_x hSub hΦ _ _ fun a _ => h_witt_vector_prop_3 (δ := -((k : ℤ) + 1)) (by linarith)
          (witt_vector_filtration_condition_witt_filtration_ideal_properties.finsum_x hSub hΦ _ _ fun l _ => h_witt_vector_prop_3 (δ := -((k : ℤ) + 1)) (by linarith)
            (hE _ hX _ ((partial_derivative_preserves_total_degree _ _).trans (hρ i))) (hV l a)) (hu a)
      · exact witt_vector_filtration_condition_witt_filtration_ideal_properties.finsum_x hSub hΦ _ _ fun a _ => h_witt_vector_prop_3 (by linarith) (hT _) (hu a)
  have h_nat_degree_bound := witt_vector_filtration_condition_witt_filtration_ideal_properties.coeff_of_eval_in_filter hSub hΦ (fun _ => -((k : ℤ) + 1)) (witt_jacobian_correction ρ x v A) existence_special_eigenvector I' I
  rw [witt_coefficient_submodule_membership] at h_nat_degree_bound
  refine hmono ?_ (h_nat_degree_bound d)
  beta_reduce
  have h0 : Finsupp.weight (0 : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ) I = 0 := by
    simp [Finsupp.weight_apply]
  have hN : -Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I' ≤
      ((k : ℤ) + 1 + 2 * m) *
        ((Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hq : (q.1.2 : ℤ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ q.2
    have hIP : (0 : ℤ) ≤ (I' q : ℤ) * (p : ℤ) ^ q.1.2 := by positivity
    nlinarith [mul_nonneg hIP (sub_nonneg.mpr hq)]
  have hW : ((Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) ≤
      k * p ^ m := by exact_mod_cast hI
  have coefficients_realizable_as_mvpolynomials : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) ^ 4 := by
    have e1 : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := by
      gcongr <;> omega
    have h3 : 3 ≤ c + k + 2 := by omega
    calc c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := e1
      _ = 3 * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := by ring
      _ ≤ (c + k + 2) * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h3
      _ = (c + k + 2) ^ 4 := by ring
  have morphism_evaluation_at_points : (c : ℤ) * (Finsupp.weight (0 : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ) I -
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I') ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * (p : ℤ) ^ m := by
    rw [h0, zero_sub]
    have hc : (0 : ℤ) ≤ c := by positivity
    have transition_matrix_existence : (0 : ℤ) ≤ (k : ℤ) + 1 + 2 * m := by positivity
    have cubic_upper_bound : (c : ℤ) * (k + 1 + 2 * m) * k ≤ (((c + k + 2) ^ 4 : ℕ) : ℤ) := by
      exact_mod_cast coefficients_realizable_as_mvpolynomials
    have pm_intertwining : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    calc (c : ℤ) * -Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : σ ⊕ ν => m + 1 =>
          (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I'
        ≤ c * (((k : ℤ) + 1 + 2 * m) * (k * p ^ m)) :=
          mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_left hW transition_matrix_existence)) hc
      _ = (c * (k + 1 + 2 * m) * k) * p ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right cubic_upper_bound pm_intertwining
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [div_le_iff₀ hp]
  have := (Int.cast_le (R := ℝ)).mpr morphism_evaluation_at_points
  push_cast at this ⊢
  linarith

end Frame

end bounded_height_framework.witt_vector_valuation_filtration.witt_filtration_ideal_properties

end
