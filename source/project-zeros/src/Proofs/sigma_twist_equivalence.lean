module

public import Proofs.automorphism_energy
public import Proofs.reduction_approximation
public import Proofs.product_pairwise_distance
public import Proofs.independent_sum_decompose
public import Proofs.depth_pair_congruence
public import Proofs.modular_cover_approximation
public import Proofs.sigma_embedding_invariant
public import Proofs.projection_contraction_props
public import Proofs.reduction_modulo_prime_power
public import Proofs.field_approximation_sieve
public import Proofs.galois_valuation_combining
import Proofs.cone_decomposition_validity
import Proofs.p_adic_sieve_approximation
import Proofs.row_operation_weight_decomp
import Proofs.row_update_equidistribution

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.sigma_twist_sum_elim
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

def sigma_twist {ν : Type} {m : ℕ} (σ : ν → ZMod m) (e : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) :
    (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m :=
  fun j => Sum.elim (fun i => e (Sum.inl i, j.2) + σ i * e (Sum.inr i, j.2)) (fun i => e (Sum.inr i, j.2)) j.1

def sigma_twist_family {ν : Type} {m : ℕ} (σ : ν → ZMod m) (E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod m) :
    (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod m :=
  fun j o => sigma_twist σ (fun j' => E j' o) j

theorem sigma_twist_inverse {ν : Type} {m : ℕ} (σ : ν → ZMod m) (e : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) :
    sigma_twist (-σ) (sigma_twist σ e) = e := by
  funext j
  obtain ⟨j, τ⟩ := j
  rcases j with i | i
  · simp only [sigma_twist, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
    ring
  · simp only [sigma_twist, Sum.elim_inr]

def sigma_twist_equiv {ν : Type} {m : ℕ} (σ : ν → ZMod m) :
    ((ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) ≃ ((ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) where
  toFun := sigma_twist σ
  invFun := sigma_twist (-σ)
  left_inv := sigma_twist_inverse σ
  right_inv e := by simpa using sigma_twist_inverse (-σ) e

def ite_equiv {ν : Type} (q q' : ν → ℕ) : ν ⊕ ν → ℕ := Sum.elim q q'

instance sum_elim_nat_nezero_sigma_twist_sum_elim {ν : Type} (q q' : ν → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] :
    ∀ j, NeZero (ite_equiv q q' j)
  | Sum.inl i => (inferInstance : NeZero (q i))
  | Sum.inr i => (inferInstance : NeZero (q' i))

def sum_elim_family_construction {D : Type} {ν : Type} {q q' : ν → ℕ} (X : ∀ i, product_finite_type → vec_mod_q D (q i)) (Y : ∀ i, product_finite_type → vec_mod_q D (q' i)) :
    ∀ j, product_finite_type → vec_mod_q D (ite_equiv q q' j)
  | Sum.inl i => X i
  | Sum.inr i => Y i

open Classical in
theorem sigma_twist_preserves_product (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {ν : Type} [Fintype ν] {A : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ∀ j, decreasing_truncated_sequence_prop n (A j))
    (hle : ∀ i τ k μ, A (Sum.inl i, τ) k μ ≤ A (Sum.inr i, τ) k μ)
    {E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable fun o j => E j o)
    (σ : ν → ZMod ((P : ℕ) ^ n)) :
    (span_of_finset_pairwise Finset.univ fun j => w.omega_is_good.parallel_set P n (A j) (sigma_twist_family σ E j)) =
      span_of_finset_pairwise Finset.univ fun j => w.omega_is_good.parallel_set P n (A j) (E j) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_neg h7]
  change w.omega_is_good.cone_module_from_family P n A (sigma_twist_family σ E) = w.omega_is_good.cone_module_from_family P n A E
  rw [main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve _ P h7, main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve _ P h7]
  congr 1
  have kernel_nonzero_2 : ∀ p : ν × (L ≃ₐ[ℚ] L),
      ((Sum.inl p.1, p.2) : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) ≠ (Sum.inr p.1, p.2) := fun p h => by simp at h
  let H : Finset (ν × (L ≃ₐ[ℚ] L)) → (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n) :=
    fun T j o => Sum.elim (fun i => if (i, j.2) ∈ T then E (Sum.inl i, j.2) o + σ i * E (Sum.inr i, j.2) o
      else E (Sum.inl i, j.2) o) (fun i => E (Sum.inr i, j.2) o) j.1
  have step : ∀ (T : Finset (ν × (L ≃ₐ[ℚ] L))) (p : ν × (L ≃ₐ[ℚ] L)), p ∉ T →
      H (insert p T) = update_add_multiple_additive_combinatorics_sieve (H T) (Sum.inl p.1, p.2) (Sum.inr p.1, p.2) (σ p.1) := by
    intro T p hp
    funext j o
    obtain ⟨j, τ⟩ := j
    rcases j with i | i
    · by_cases h : (i, τ) = p
      · subst h
        simp [H, update_add_multiple_additive_combinatorics_sieve, hp]
      · have h' : ((Sum.inl i, τ) : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) ≠ (Sum.inl p.1, p.2) := by
          intro he
          apply h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at he
          exact Prod.ext he.1 he.2
        simp [H, update_add_multiple_additive_combinatorics_sieve, Function.update_apply, h', h]
    · simp [H, update_add_multiple_additive_combinatorics_sieve, Function.update_apply]
  have key : ∀ T : Finset (ν × (L ≃ₐ[ℚ] L)), (uniform_random_variable fun o j => H T j o) ∧
      Cone.cone_module_from_family (w.omega_is_good.sys P h7) n A (fun o j => H T j o) = Cone.cone_module_from_family (w.omega_is_good.sys P h7) n A fun o j => E j o := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : H ∅ = E := by
        funext j o
        obtain ⟨j, τ⟩ := j
        rcases j with i | i <;> simp [H]
      rw [h0]
      exact ⟨hE, rfl⟩
    | @insert p T hpT ih =>
      rw [step T p hpT]
      refine ⟨additive_combinatorics_sieve.row_update_energy_increment.independence_add_right ih.1 (kernel_nonzero_2 p) (σ p.1), ?_⟩
      rw [← ih.2]
      have h_nilpotent_3 : ∀ m, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ),
          A (Sum.inl p.1, p.2) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (Sum.inr p.1, p.2) m μ :=
        fun m μ _ => by simpa using hle p.1 p.2 m μ
      have h_approx_cond_14 := Cone.invariant_under_update (w.omega_is_good.sys P h7) hA (kernel_nonzero_2 p) (0 : Fin 2) h_nilpotent_3 1 (σ p.1) ih.1
      rw [← h_approx_cond_14]
      congr 1
      funext o j
      by_cases hj : j = (Sum.inl p.1, p.2)
      · subst hj; simp [update_add_multiple_additive_combinatorics_sieve]
      · simp [update_add_multiple_additive_combinatorics_sieve, Function.update_apply, hj]
  have cubic_diophantine_bound_for_helper_fn : sigma_twist_family σ E = H Finset.univ := by
    funext j o
    obtain ⟨j, τ⟩ := j
    rcases j with i | i <;> simp [H, sigma_twist_family, sigma_twist]
  rw [cubic_diophantine_bound_for_helper_fn]
  exact (key Finset.univ).2

theorem sigma_twist_approximation_bound (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ} {ε δ : ℝ}
    {ν : Type} [Fintype ν] [DecidableEq ν] {E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)}
    {V W V' : ν → product_finite_type → 𝓞 L} (hE : w.evasion_condition_field_sieve_construction_2 P n ε E (Sum.elim V W)) (s : ν → 𝓞 L)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h : ∀ i, probability_x (fun o => V' i o ≠ V i o + s i * W i o) ≤ δ) :
    w.evasion_condition_field_sieve_construction_2 P n (δ + 2 * ε) (sigma_twist_family (fun i => w.sieve_map_definition P n (s i)) E) (Sum.elim V' W) := by
  classical
  unfold additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.evasion_condition_field_sieve_construction_2 at hE ⊢
  obtain ⟨hU, hpr⟩ := hE
  refine ⟨?_, fun α τ' => ?_⟩
  · have hU' : uniform_random_variable (fun o j => E j o) := by convert hU
    convert entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map      hU' (sigma_twist_equiv fun i => w.sieve_map_definition P n (s i)) <;> rfl
  · rcases α with i | i
    · have h_tendsto_5 : τ' • s i = s i := by
        rcases hs i with h1 | h1 <;> rw [h1]
        · exact smul_one τ'
        · rw [smul_neg, smul_one]
      have h0 := hpr (Sum.inl i) τ'
      have h1 := hpr (Sum.inr i) τ'
      simp only [Sum.elim_inl, Sum.elim_inr] at h0 h1 ⊢
      have hsub : {o | sigma_twist_family (fun i => w.sieve_map_definition P n (s i)) E (Sum.inl i, τ') o ≠ w.sieve_map_definition P n (τ' • V' i o)} ⊆
          ({o | E (Sum.inl i, τ') o ≠ w.sieve_map_definition P n (τ' • V i o)} ∪ {o | E (Sum.inr i, τ') o ≠ w.sieve_map_definition P n (τ' • W i o)}) ∪
            {o | V' i o ≠ V i o + s i * W i o} := by
        intro o ho
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        apply ho
        obtain ⟨⟨e0, e1⟩, eval_at_point_derivation_wronskian_galois_invariance⟩ := hn
        simp only [sigma_twist_family, sigma_twist, Sum.elim_inl]
        rw [e0, e1, eval_at_point_derivation_wronskian_galois_invariance, smul_add, smul_mul', h_tendsto_5, map_add, w.reduction_multiplicative_field_sieve_construction hP]
      calc probability_x (fun o => sigma_twist_family (fun i => w.sieve_map_definition P n (s i)) E (Sum.inl i, τ') o ≠ w.sieve_map_definition P n (τ' • V' i o))
          ≤ well_typed_assignment.real (({o | E (Sum.inl i, τ') o ≠ w.sieve_map_definition P n (τ' • V i o)} ∪
              {o | E (Sum.inr i, τ') o ≠ w.sieve_map_definition P n (τ' • W i o)}) ∪ {o | V' i o ≠ V i o + s i * W i o}) :=
            measureReal_mono hsub
        _ ≤ (ε + ε) + δ := by
            refine (measureReal_union_le _ _).trans (add_le_add ?_ (h i))
            exact (measureReal_union_le _ _).trans (add_le_add h0 h1)
        _ = δ + 2 * ε := by ring
    · have h1 := hpr (Sum.inr i) τ'
      have hε : 0 ≤ ε := le_trans measureReal_nonneg h1
      have hδ : 0 ≤ δ := le_trans measureReal_nonneg (h i)
      simp only [Sum.elim_inr] at h1 ⊢
      have h_approx_cond_14 : ∀ o, sigma_twist_family (fun i => w.sieve_map_definition P n (s i)) E (Sum.inr i, τ') o = E (Sum.inr i, τ') o := fun o => by
        simp only [sigma_twist_family, sigma_twist, Sum.elim_inr]
      simp only [h_approx_cond_14]
      linarith

theorem field_family_pairing {D : Type} [Fintype D] [DecidableEq D] {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, product_finite_type → vec_mod_q D (q i)} {Y : ∀ i, product_finite_type → vec_mod_q D (q' i)}
    (h : uniform_random_variable (shifted_pair (fun o i => X i o) (fun o i => Y i o))) : uniform_random_variable fun o j => sum_elim_family_construction X Y j o := by
  have h' := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map h
    (Equiv.sumPiEquivProdPi fun j => vec_mod_q D (ite_equiv q q' j)).symm
  convert h' using 1
  funext o j
  rcases j with i | i <;> rfl

theorem sum_elim_component_independence {D : Type} [Fintype D] [DecidableEq D] {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, product_finite_type → vec_mod_q D (q i)} {Y : ∀ i, product_finite_type → vec_mod_q D (q' i)}
    (h : uniform_random_variable fun o j => sum_elim_family_construction X Y j o) (j : ν ⊕ ν) : uniform_random_variable (sum_elim_family_construction X Y j) :=
  entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst (E := sum_elim_family_construction X Y j) (E' := fun o (k : {k // k ≠ j}) => sum_elim_family_construction X Y k o)
    (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map h (Equiv.piSplitAt j _))

theorem depth_bound_sum_elim {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a a' : ν → bounded_measurable_function L} (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T)
    (ha : ∀ i, chain_and_tails_property w sc c B m (a i)) (ha' : ∀ i, chain_and_tails_property w sc c B m (a' i)) (hq : ∀ i, is_admissible_packing w sc m (q i))
    (hq' : ∀ i, is_admissible_packing w sc m (q' i)) {X : ∀ i, product_finite_type → vec_mod_q w.D (q i)} {Y : ∀ i, product_finite_type → vec_mod_q w.D (q' i)}
    (hXY : uniform_random_variable (shifted_pair (fun o i => X i o) (fun o i => Y i o))) :
    w.good_reduction_element (sieve_parameter_context.depth sc m) (fun p : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) => Sum.elim a a' p.1 p.2)
      (Sum.elim (fun i => w.twisted_module_map 1 (X i)) fun i => w.twisted_module_map 1 (Y i))
      ((span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) (q i) (X i)) ⊞₂ span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a' i) (q' i) (Y i)) := by
  classical
  have hU := field_family_pairing hXY
  have h_obtained_3 : ∀ j, uniform_random_variable (sum_elim_family_construction X Y j) := sum_elim_component_independence hU
  have haS : ∀ j, chain_and_tails_property w sc c B m (Sum.elim a a' j) := fun j => by
    rcases j with i | i
    exacts [ha i, ha' i]
  have q_in_set : ∀ j, is_admissible_packing w sc m (ite_equiv q q' j) := fun j => by
    rcases j with i | i
    exacts [hq i, hq' i]
  have hT : (Fintype.card (ν ⊕ ν) : ℝ) ≤ sc.T := by
    rw [Fintype.card_sum]
    push_cast
    linarith
  have h := R.h_main_bound_8 (ν := ν ⊕ ν) m (Sum.elim a a') (ite_equiv q q') (sum_elim_family_construction X Y) (fun _ => 1) hT haS q_in_set h_obtained_3
    (fun _ => le_rfl)
  have smear_eq_sum_elim : (fun p : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) => (fun _ : ν ⊕ ν => (1 : ℝ≥0)) p.1 • Sum.elim a a' p.1 p.2) =
      fun p => Sum.elim a a' p.1 p.2 := by
    funext p
    exact one_smul _ _
  have h_homogeneous : (fun j => w.twisted_module_map 1 (sum_elim_family_construction X Y j)) = Sum.elim (fun i => w.twisted_module_map 1 (X i)) fun i => w.twisted_module_map 1 (Y i) := by
    funext j
    rcases j with i | i <;> rfl
  have height_product_bound_height_invariance_and_dependence : (span_of_finset_pairwise Finset.univ fun j => (fun _ : ν ⊕ ν => (1 : ℝ≥0)) j •
      R.sieve_map_definition (Sum.elim a a' j) (ite_equiv q q' j) (sum_elim_family_construction X Y j)) =
      (span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) (q i) (X i)) ⊞₂ span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a' i) (q' i) (Y i) := by
    simp only [one_smul]
    exact spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_sum_sum_type_decompose hU _ (fun j => R.apply_satisfies _ (haS j) (q_in_set j) (h_obtained_3 j))
      (fun j => R.fix _ (haS j) (q_in_set j) (h_obtained_3 j))
  rw [smear_eq_sum_elim, h_homogeneous, height_product_bound_height_invariance_and_dependence] at h
  exact h

theorem multi_index_reconstruction_distance {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' q'' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)] {a a' : ν → bounded_measurable_function L}
    (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, chain_and_tails_property w sc c B m (a i)) (ha' : ∀ i, chain_and_tails_property w sc c B m (a' i))
    (hle : ∀ i τ k μ, a i τ k μ ≤ a' i τ k μ) (hq : ∀ i, is_admissible_packing w sc m (q i)) (hq' : ∀ i, is_admissible_packing w sc m (q' i))
    (hq'' : ∀ i, is_admissible_packing w sc m (q'' i)) {X : ∀ i, product_finite_type → vec_mod_q w.D (q i)} {Y : ∀ i, product_finite_type → vec_mod_q w.D (q' i)}
    {X' : ∀ i, product_finite_type → vec_mod_q w.D (q'' i)} (hXY : uniform_random_variable (shifted_pair (fun o i => X i o) (fun o i => Y i o)))
    (h_proper_analytic_30 : uniform_random_variable (shifted_pair (fun o i => X' i o) (fun o i => Y i o))) (s : ν → 𝓞 L) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ i, probability_x (fun o => w.twisted_module_map 1 (X' i) o ≠ w.twisted_module_map 1 (X i) o + s i * w.twisted_module_map 1 (Y i) o) ≤ sc.τ / 8) :
    dist ((span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) (q'' i) (X' i)) ⊞₂ span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a' i) (q' i) (Y i))
      ((span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) (q i) (X i)) ⊞₂ span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a' i) (q' i) (Y i)) ≤
      sc.e * sc.T ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ν with h_nonneg_12 | ⟨⟨i₀⟩⟩
  ·
    have h0 : ∀ f : ν → w.W.M.F, span_of_finset_pairwise Finset.univ f = 0 := fun f => by
      rw [Finset.univ_eq_empty]
      unfold span_of_finset_pairwise
      simp
    simp only [h0, dist_self]
    exact mul_nonneg (le_of_lt sc.chain_edge_lengths_positive) (sq_nonneg _)
  obtain ⟨hm1, hmn, g, sieve_card_bound, -, -⟩ := ha i₀
  have depth_n_eq_m : (sieve_parameter_context.depth sc m).n = m := sieve_parameter_context.depth_n_equals_m hm1 hmn
  have hx := depth_bound_sum_elim R hν ha ha' hq'' hq' h_proper_analytic_30
  have hx' := depth_bound_sum_elim R hν ha ha' hq hq' hXY
  obtain ⟨⟨⟨-, term_dkpmwk⟩, -, -, h_bound_122, term_rcuemq, -⟩, -, volume_real_thin_eq, supported_by_k_3⟩ := sieve_card_bound
  have opaque_X_property_from_group_data : w.tendsto_to_zero_transverse_tendsto sc.ω := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.omega_is_valid w volume_real_thin_eq
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have tower_degree_lower_bound : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have h_supported_by_k_2 : 1 ≤ w.supported_by_K_only := moller_column_decomposition.trans tower_degree_lower_bound
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have c_lt_length : w.supported_by_K_only ≤ sc.T := (le_self_pow₀ h_supported_by_k_2 (by norm_num : (10 : ℕ) ≠ 0)).trans supported_by_k_3
  have h32 : 32 * w.supported_by_K_only ≤ sc.T := by
    rcases le_or_gt w.supported_by_K_only 2 with h2 | h2
    · linarith
    · have h_sub_ne_zero : (2 : ℝ) ^ 9 ≤ w.supported_by_K_only ^ 9 := pow_le_pow_left₀ (by norm_num) h2.le 9
      have eval_sum_result : w.supported_by_K_only ^ 10 = w.supported_by_K_only * w.supported_by_K_only ^ 9 := by ring
      nlinarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : sc.T ≤ g.β := (le_self_pow₀ analytic_approx hc0).trans h_bound_122
  have beta_ne_zero : 0 < g.β := by linarith
  have h_product_ge_one : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_product_ge_one hc0).trans term_rcuemq
  have h_lo_le_one : 1 ≤ sc.lo := h_product_ge_one.trans hlo
  have hτ : 0 < sc.τ := sc.tau_positive_2
  have h_tau_fixed_2 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right term_dkpmwk beta_ne_zero.le
    rwa [inv_mul_cancel₀ beta_ne_zero.ne'] at this
  have h_card_bound_46 : (Fintype.card w.D : ℝ) ≤ sc.τ / 32 * sc.lo := by
    have e1 : sc.τ * (g.β * sc.T) ≤ sc.τ * sc.lo := mul_le_mul_of_nonneg_left hlo hτ.le
    have e2 : sc.τ * g.β * (32 * w.supported_by_K_only) ≤ sc.τ * g.β * sc.T :=
      mul_le_mul_of_nonneg_left h32 (by positivity)
    have eval_rename_sum_inr_eq_aeval_map : w.supported_by_K_only ≤ sc.τ * g.β * w.supported_by_K_only := le_mul_of_one_le_left (by linarith) h_tau_fixed_2
    linarith
  have h_local_analytic_frac : Loc (fun _ : product_finite_type => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have h_alg_indep_apply : H (fun _ : product_finite_type => ()) ≤ (sieve_parameter_context.depth sc m).T ^ 2 := by
    have : H (fun _ : product_finite_type => ()) = 0 := by simp [H, probability_x]
    rw [this]
    positivity
  have key := distance_bound_via_reduction (sd := sieve_parameter_context.depth sc m) c_lt_length opaque_X_property_from_group_data hx hx' h_local_analytic_frac h_local_analytic_frac h_alg_indep_apply h_alg_indep_apply
    (s := 0) (s' := 0) zero_le_one zero_le_one (η := 0) ?_
  · simp only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right] at key
    calc _ ≤ 0 + (sieve_parameter_context.depth sc m).e * (sieve_parameter_context.depth sc m).T ^ 2 := key
      _ = sc.e * sc.T ^ 2 := by rw [zero_add]; rfl
  intro P hP
  have hSp : P ∈ w.multiplicative_submultiplicative := opaque_X_property_from_group_data hP
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have log_height_nonneg : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans h_diag
  have p_eq_maximal_ideal : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag m
  have pow_nonneg_y : 0 ≤ sc.Y ^ m := pow_nonneg log_height_nonneg m
  set Q : ℕ := ⌈sc.Y ^ m * sc.lo⌉₊ with q_zero_eq
  have ym_lo_le_q : sc.Y ^ m * sc.lo ≤ (Q : ℝ) := Nat.le_ceil _
  have prime_le_pb : ∀ j, Q ≤ ite_equiv q q' j := fun j => by
    rcases j with i | i
    · exact Nat.ceil_le.2 (hq i).1
    · exact Nat.ceil_le.2 (hq' i).1
  have h_pow_le_mul : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m * sc.lo := p_eq_maximal_ideal.trans (le_mul_of_one_le_right pow_nonneg_y h_lo_le_one)
  have hPQ : (P : ℕ) ^ (sieve_parameter_context.depth sc m).n ≤ Q := by
    rw [depth_n_eq_m]
    have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ (Q : ℝ) := by
      push_cast
      exact h_pow_le_mul.trans ym_lo_le_q
    exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast P.prop.one_lt.le)
  have q_pos_3 : (0 : ℝ) < (Q : ℝ) := by linarith
  have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (sieve_parameter_context.depth sc m).n : ℕ) : ℝ) / (Q : ℝ) ≤ sc.τ / 32 := by
    rw [div_le_iff₀ q_pos_3, depth_n_eq_m]
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
          mul_le_mul_of_nonneg_left p_eq_maximal_ideal (by positivity)
      _ ≤ sc.τ / 32 * sc.lo * sc.Y ^ m := mul_le_mul_of_nonneg_right h_card_bound_46 pow_nonneg_y
      _ = sc.τ / 32 * (sc.Y ^ m * sc.lo) := by ring
      _ ≤ sc.τ / 32 * (Q : ℝ) := mul_le_mul_of_nonneg_left ym_lo_le_q (by positivity)
  obtain ⟨E', h_k_exists_2⟩ := w.existence_of_modular_bound hSp (sieve_parameter_context.depth sc m).n (ν := ν ⊕ ν) (q := ite_equiv q q') Q hPQ prime_le_pb
    (sum_elim_family_construction X Y) (field_family_pairing hXY)
  have h_homogeneous : (fun j => w.twisted_module_map 1 (sum_elim_family_construction X Y j)) = Sum.elim (fun i => w.twisted_module_map 1 (X i)) fun i => w.twisted_module_map 1 (Y i) := by
    funext j
    rcases j with i | i <;> rfl
  rw [h_homogeneous] at h_k_exists_2
  have hE := sigma_twist_approximation_bound w hSp h_k_exists_2 s hs h
  have hA : ∀ j : (ν ⊕ ν) × (L ≃ₐ[ℚ] L), decreasing_truncated_sequence_prop (sieve_parameter_context.depth sc m).n (Sum.elim a a' j.1 j.2) := by
    rintro ⟨j, τ⟩
    rw [depth_n_eq_m]
    rcases j with i | i
    · obtain ⟨-, -, g, -, -, hon⟩ := ha i
      exact (hon τ).1
    · obtain ⟨-, -, g, -, -, hon⟩ := ha' i
      exact (hon τ).1
  refine ⟨sigma_twist_family (fun i => w.sieve_map_definition P (sieve_parameter_context.depth sc m).n (s i)) E', E',
    ⟨hE.1, fun α τ => (hE.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩,
    ⟨h_k_exists_2.1, fun α τ => (h_k_exists_2.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩, ?_⟩
  have hcone := sigma_twist_preserves_product w (A := fun j => Sum.elim a a' j.1 j.2) (E := E') hA
    (fun i τ k μ => hle i τ k μ) (by convert h_k_exists_2.1) (fun i => w.sieve_map_definition P (sieve_parameter_context.depth sc m).n (s i))
  simp only [hcone, dist_self, le_refl]

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.sigma_twist_sum_elim
