import Proofs.witt_vector_filtration_11
import Proofs.truncated_witt_construction

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.witt_filtration_ideal_properties
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open Fintype (card)

section step_finite_decomposition
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]

def filtration_by_level (L : ℤ) (n : ℤ) (U : ℕ) : Submodule K S :=
  if L * U ≤ n then ⊤ else ⊥

private theorem mem_filtration_iff_coeff {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S} {n : ℤ}
    {f : computable_with_exp_bound S fun _ : μ => m + 1} :
    f ∈ filter_ideal_mv_poly p m Ψ n ↔
      ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : μ => m + 1 => p ^ v.1.2) d) :=
  Iff.rfl

theorem filtration_is_admissible_witt_filtration_ideal_properties (p m : ℕ) (L : ℤ) :
    filtration_structure_witt_filtration_ideal_properties (filter_ideal_mv_poly (μ := μ) p m (filtration_by_level (K := K) (S := S) L)) := by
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
    (C s : computable_with_exp_bound S fun _ : μ => m + 1) ∈ filter_ideal_mv_poly p m (filtration_by_level (K := K) L) n := by
  classical
  rw [mem_filtration_iff_coeff]
  intro d
  rw [coeff_C]
  split_ifs with h
  · subst h
    simp [filtration_by_level, hn]
  · exact zero_mem _

theorem var_in_filtration_level {p m : ℕ} {L n : ℤ} (v : tree_node_tree_pullback_submodule fun _ : μ => m + 1)
    (hn : L * p ^ v.1.2 ≤ n) :
    (X v : computable_with_exp_bound S fun _ : μ => m + 1) ∈ filter_ideal_mv_poly p m (filtration_by_level (K := K) L) n := by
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

theorem weight_of_weighted_exponent (A : Finset κ) (L : ℤ) (I : spanning_communicator_condition fun _ : κ => m + 1) :
    Finsupp.weight (weighted_exponent_on_subset (p := p) A L) I = L * ∑ a ∈ A, (iterated_power_tower_bounded_height_finiteness p I a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, iterated_power_tower_bounded_height_finiteness, Nat.cast_sum, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [weighted_exponent_on_subset, Nat.cast_mul, Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, mul_ite,
    mul_zero]
  rw [Finset.sum_ite_eq, nsmul_eq_mul]
  split_ifs <;> ring

theorem filtration_map_witt_vector {R : Type} [CommRing R] {L : ℤ} {A : Finset κ}
    (f : R →+* truncated_witt_vector_type m S ν κ A) (hf : ∀ r, ∃ s : S, f r = C (C s)) (y : WittVector p R) :
    graded_submodule_family p m (filter_ideal_mv_poly (μ := ν × A) p m (filtration_by_level (K := K) L)) (weighted_exponent_on_subset (p := p) A L) 0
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

theorem filtration_of_substitution (hSub : phase_map_structure_matrix_quadratic_forms_2) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : valuation_ring_structure p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) {L : ℤ}
    (hL : 0 ≤ L) (l : σ ⊕ ν) :
    graded_submodule_family p m (filter_ideal_mv_poly (μ := ν × A) p m (filtration_by_level (K := K) L)) (weighted_exponent_on_subset (p := p) A L) 0
      (main_witt_vector_construction ρ x v A l) := by
  have hΦ := filtration_is_admissible_witt_filtration_ideal_properties (K := K) (S := S) (μ := ν × A) p m L
  have witt_vector_additive : ∀ {a b : WittVector p (truncated_witt_vector_type m S ν κ A)},
      graded_submodule_family p m (filter_ideal_mv_poly (μ := ν × A) p m (filtration_by_level (K := K) L)) (weighted_exponent_on_subset (p := p) A L) 0 a →
      graded_submodule_family p m (filter_ideal_mv_poly (μ := ν × A) p m (filtration_by_level (K := K) L)) (weighted_exponent_on_subset (p := p) A L) 0 b →
      graded_submodule_family p m (filter_ideal_mv_poly (μ := ν × A) p m (filtration_by_level (K := K) L)) (weighted_exponent_on_subset (p := p) A L) 0
        (a * b) := fun ha hb => by
    have := graded_submodule_family.mul hSub hΦ ha hb
    rwa [zero_add] at this
  have hK : ∀ b : WittVector p K, graded_submodule_family p m (filter_ideal_mv_poly (μ := ν × A) p m (filtration_by_level (K := K) L))
      (weighted_exponent_on_subset (p := p) A L) 0 (WittVector.map (algebraMap K (truncated_witt_vector_type m S ν κ A)) b) :=
    filtration_map_witt_vector _ fun r => ⟨algebraMap K S r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hS : ∀ s : WittVector p S, graded_submodule_family p m (filter_ideal_mv_poly (μ := ν × A) p m (filtration_by_level (K := K) L))
      (weighted_exponent_on_subset (p := p) A L) 0 (WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) s) :=
    filtration_map_witt_vector _ fun r => ⟨r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hu : ∀ a : κ, graded_submodule_family p m (filter_ideal_mv_poly (μ := ν × A) p m (filtration_by_level (K := K) L))
      (weighted_exponent_on_subset (p := p) A L) 0 (teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound S fun _ : ν × A => m + 1) a) :=
    fun a => graded_submodule_family.teichm_ller_lift hΦ a fun j hj => by
      have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j * L := by positivity
      simp only [weighted_exponent_on_subset]
      split_ifs <;> nlinarith
  have hfr : ∀ l, graded_submodule_family p m (filter_ideal_mv_poly (μ := ν × A) p m (filtration_by_level (K := K) L))
      (weighted_exponent_on_subset (p := p) A L) 0 (matrix_column_witt_sum (m := m) v A l) := fun l =>
    graded_submodule_family.G_sum hSub hΦ _ _ fun a _ => witt_vector_additive (hS _) (hu a)
  have aeval_homogeneous_scaling_independence_valuation : ∀ z : σ ⊕ ν → WittVector p (truncated_witt_vector_type m S ν κ A),
      (∀ l, graded_submodule_family p m (filter_ideal_mv_poly (μ := ν × A) p m (filtration_by_level (K := K) L)) (weighted_exponent_on_subset (p := p) A L) 0
        (z l)) → ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K),
      graded_submodule_family p m (filter_ideal_mv_poly (μ := ν × A) p m (filtration_by_level (K := K) L)) (weighted_exponent_on_subset (p := p) A L) 0
        (eval₂ (WittVector.map (algebraMap K (truncated_witt_vector_type m S ν κ A))) z F) :=
    fun z hz F => graded_submodule_family.eval hSub hΦ _ z hK hz F
  have hx : ∀ l, graded_submodule_family p m (filter_ideal_mv_poly (μ := ν × A) p m (filtration_by_level (K := K) L))
      (weighted_exponent_on_subset (p := p) A L) 0 (WittVector.map (algebraMap S (truncated_witt_vector_type m S ν κ A)) (x l)) :=
    fun l => hS _
  cases l with
  | inl s => exact hfr _
  | inr i =>
    have hT : ∀ a : A, graded_submodule_family p m (filter_ideal_mv_poly (μ := ν × A) p m (filtration_by_level (K := K) L))
        (weighted_exponent_on_subset (p := p) A L) (-L)
        (WittVector.map C (truncated_witt_vector_from_coeff (m := m) ρ x v A (i, a))) := fun a =>
      graded_submodule_family.witt_vector_coeff_bound _ fun j hj => by
        simp only [truncated_witt_vector_from_coeff, WittVector.coeff_mk, dif_pos (show j < m + 1 by omega)]
        refine var_in_filtration_level _ ?_
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        nlinarith
    have h_u_leq_abs_a : ∀ a : A, graded_submodule_family p m (filter_ideal_mv_poly (μ := ν × A) p m (filtration_by_level (K := K) L))
        (weighted_exponent_on_subset (p := p) A L) L
        (teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound S fun _ : ν × A => m + 1) a) := fun a =>
      graded_submodule_family.teichm_ller_lift hΦ (a : κ) fun j hj => by
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        simp only [weighted_exponent_on_subset, if_pos a.2]
        nlinarith
    show graded_submodule_family _ _ _ _ _ (_ + _ + _)
    refine (graded_submodule_family.add hSub hΦ (graded_submodule_family.add hSub hΦ ?_ ?_).1 ?_).1
    · exact graded_submodule_family.sub_2 hSub hΦ (graded_submodule_family.sub_2 hSub hΦ (aeval_homogeneous_scaling_independence_valuation _ (fun l => (graded_submodule_family.add hSub hΦ (hx l) (hfr l)).1) _)
        (aeval_homogeneous_scaling_independence_valuation _ hx _)) (graded_submodule_family.G_sum hSub hΦ _ _ fun l _ => witt_vector_additive (aeval_homogeneous_scaling_independence_valuation _ hx _) (hfr l))
    · exact graded_submodule_family.G_sum hSub hΦ _ _ fun a _ =>
        witt_vector_additive (graded_submodule_family.G_sum hSub hΦ _ _ fun l _ => witt_vector_additive (aeval_homogeneous_scaling_independence_valuation _ hx _) (hS _)) (hu a)
    · refine graded_submodule_family.G_sum hSub hΦ _ _ fun a _ => ?_
      have := graded_submodule_family.mul hSub hΦ (hT a) (h_u_leq_abs_a a)
      rwa [neg_add_cancel] at this

theorem weight_bound_from_coeff_nonzero (hSub : phase_map_structure_matrix_quadratic_forms_2)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1)
    (I : spanning_communicator_condition fun _ : κ => m + 1) (d : spanning_communicator_condition fun _ : ν × A => m + 1)
    (h : ((ev (computable_with_exp_bound S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (main_witt_vector_construction ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : ν × A => m + 1 => p ^ q.1.2) d ≤ ∑ a ∈ A, iterated_power_tower_bounded_height_finiteness p I a := by
  set E : ℤ := Finsupp.weight (fun w : tree_node_tree_pullback_submodule fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 * (2 * w.1.2)) I'
    with hE
  have h_e_eq_zero : 0 ≤ E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have h_k_exists_2 : Finsupp.weight (fun w : tree_node_tree_pullback_submodule fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * ((fun _ => (0 : ℤ)) w.1.1 - 2 * w.1.2)) I' = -E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hΦ := filtration_is_admissible_witt_filtration_ideal_properties (K := K) (S := S) (μ := ν × A) p m (E + 1)
  have hmem := graded_submodule_family.monomial_2 hSub hΦ (fun _ => (0 : ℤ)) (main_witt_vector_construction ρ x v A)
    (filtration_of_substitution hSub ρ x v A (by linarith)) I' I
  rw [mem_filtration_iff_coeff] at hmem
  have hd := hmem d
  rw [h_k_exists_2, weight_of_weighted_exponent] at hd
  unfold filtration_by_level at hd
  split_ifs at hd with hc
  · have hT : (0 : ℤ) ≤ ∑ a ∈ A, (iterated_power_tower_bounded_height_finiteness p I a : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    have key : ((Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : ν × A => m + 1 => p ^ q.1.2) d  : ℕ) : ℤ) ≤
        ∑ a ∈ A, (iterated_power_tower_bounded_height_finiteness p I a : ℤ) := by
      by_contra hlt
      push_neg at hlt
      have h1 : ∑ a ∈ A, (iterated_power_tower_bounded_height_finiteness p I a : ℤ) + 1 ≤
          ((Finsupp.weight (fun q : tree_node_tree_pullback_submodule fun _ : ν × A => m + 1 => p ^ q.1.2) d : ℕ) : ℤ) := by
        omega
      nlinarith
    exact_mod_cast key
  · exact absurd (by simpa using hd) h
end Frame

end bounded_height_framework_2.witt_vector_valuation_filtration.witt_filtration_ideal_properties
