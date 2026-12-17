module
public import Proofs.number_field_p_adic
public import Proofs.weight_submodule_monotone

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer.reduction_step_mod_p
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V

variable {p : ℕ} [Fact p.Prime]

def witt_frobenius_coeff_map (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem witt_frobenius_coeff_formula {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    witt_frobenius_coeff_map p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

def witt_vector_coefficient_power (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : witt_mv_polynomial K n ι :=
  (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

variable {K : Type} [Field K] {n : ℕ}

def index_of_positive_depth_element {ι : Type} (hn : 0 < n) (l : ι) : tree_node_tree_pullback_submodule fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem witt_coeff_zero_evaluation {ι : Type} (hn : 0 < n) (l : ι) :
    (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 = X (index_of_positive_depth_element hn l) := by
  simp [teichm_ller_lift, hn, index_of_positive_depth_element]

omit [Fact p.Prime] in
theorem witt_eval_coeff_zero {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (l : ι) :
    ev K _ x ((teichm_ller_lift p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [witt_coeff_zero_evaluation hn]
  exact ev_X_eq_coeff (K := K) x _

theorem ev_ghost_component {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (l : ι) :
    ev K _ x (witt_vector_coefficient_power p K n l) = witt_frobenius_coeff_map p n S (x l) := by
  rw [witt_vector_coefficient_power, map_pow, witt_eval_coeff_zero hn, witt_frobenius_coeff_formula]

theorem ghost_component_in_weighted_ball {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    witt_vector_coefficient_power p K n l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [witt_vector_coefficient_power, witt_coeff_zero_evaluation hn, X_pow_eq_monomial]
  refine mem_closed_sublevel_iff.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), dual_vector_sum_formula, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [monomial_weight, index_of_positive_depth_element, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem ghost_component_in_unit_ball {ι : Type} (hn : 0 < n) (l : ι) : witt_vector_coefficient_power p K n l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 1 :=
  ghost_component_in_weighted_ball hn 1 l

theorem membership_monotone_in_upper_bound {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : witt_mv_polynomial K n ι} (h : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω a) (hab : a ≤ b) :
    A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω b :=
  mem_closed_sublevel_iff.2 fun c hc => (mem_closed_sublevel_iff.1 h c hc).trans hab

theorem ball_weight_bound {ι : Type} {ω : ι → ℝ} {A : witt_mv_polynomial K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ weight_eq_submodule p _ K 1 c) : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (t₀ * c) := by
  refine weight_submodule_polynomial_decomposition.weight_le_submodule_monotone_params (ω' := fun _ => t₀) hω le_rfl (mem_closed_sublevel_iff.2 fun a ha => le_of_eq ?_)
  rw [← mem_valuation_set_iff_val_eq.1 h a ha]
  simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem ball_product_bound {ι α : Type} (s : Finset α) (A : α → witt_mv_polynomial K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem eval_commutes_with_reindex {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [witt_eval_hom_witt_vector_polynomial_idioms, WittVector.map_coeff]
    · simp [witt_eval_hom_witt_vector_polynomial_idioms, witt_eval_coeff_zero hn]
  exact DFunLike.congr_fun h F

theorem specialize_commutes_with_map_witt_vector_ghost_component_ball_bounds {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    witt_eval_hom_witt_vector_polynomial_idioms p K x (specialize c F) = ring_hom_from_pq (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (witt_eval_hom_witt_vector_polynomial_idioms p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      ring_hom_from_pq (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [witt_eval_hom_witt_vector_polynomial_idioms, ring_hom_from_pq]
  exact DFunLike.congr_fun h F

theorem ev_coeff_zero_pow {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S)
    (h : MvPolynomial ι K) : ev K _ x (map_stab p (fun _ : ι => n) K h) = aeval (fun l => witt_frobenius_coeff_map p n S (x l)) h := by
  have : (ev K _ x).comp (map_stab p (fun _ : ι => n) K) = aeval fun l => witt_frobenius_coeff_map p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, map_stab, aeval_X, aeval_X]
    show ev K _ x (witt_vector_coefficient_power p K n l) = _
    exact ev_ghost_component hn x l
  exact DFunLike.congr_fun this h

theorem constant_coeff_ghost_bound [CharP K p] {α : Type} (hn : 0 < n) (F : MvPolynomial α (WittVector p K)) :
    (witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((witt_frobenius_coeff_map p n (witt_mv_polynomial K n α)).comp (WittVector.map (algebraMap K (witt_mv_polynomial K n α))))
        (fun a => witt_vector_coefficient_power p K n a) F := by
    rw [← witt_frobenius_coeff_formula, witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((witt_frobenius_coeff_map p n (witt_mv_polynomial K n α)).comp (WittVector.map (algebraMap K (witt_mv_polynomial K n α)))) (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [witt_frobenius_coeff_formula, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (membership_monotone_in_upper_bound (ball_product_bound _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_unit_ball hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

section Homogenize
variable {σ : Type}

def weighted_homogenize (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

theorem support_degree_le_total_degree_witt_vector_ghost_component_ball_bounds {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem homogenize_is_homogeneous_witt_vector_ghost_component_ball_bounds {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (weighted_homogenize e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := support_degree_le_total_degree_witt_vector_ghost_component_ball_bounds he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aeval_homogenize_preserved {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (weighted_homogenize e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [weighted_homogenize, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := support_degree_le_total_degree_witt_vector_ghost_component_ball_bounds he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ), Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) * ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem homogenize_nonzero_witt_vector_ghost_component_ball_bounds {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    weighted_homogenize e h ≠ 0 := by
  intro H
  have := aeval_homogenize_preserved (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize

theorem rational_function_vanishes {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : witt_mv_polynomial K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (α ⊕ β) S),
      (witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ Sum.inl) den * x (.inr l) = witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    witt_vanishing_criterion p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have is_unit_preserved_under_ring_map : ∀ F, witt_eval_hom_witt_vector_polynomial_idioms p K (main_hypothesis_structure_valuation_geometric_conditions_2.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ Sum.inl) F) := by
    intro F
    have : witt_eval_hom_witt_vector_polynomial_idioms p K (main_hypothesis_structure_valuation_geometric_conditions_2.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [witt_eval_hom_witt_vector_polynomial_idioms, WittVector.map_coeff]
      · simp [witt_eval_hom_witt_vector_polynomial_idioms, main_hypothesis_structure_valuation_geometric_conditions_2.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (main_hypothesis_structure_valuation_geometric_conditions_2.map (j : S →+* AlgebraicClosure S) x)
    (by rw [is_unit_preserved_under_ring_map, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map, ← hrel l, map_mul]; rfl)
  rw [← ev_map_commute] at key
  exact hj (by rw [key, map_zero])

theorem mul_assoc_of_left_inverse {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) : u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem witt_vector_unit_zeroth_coeff_nonzero {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) : y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem injective_witt_vector_ghost_component_ball_bounds {σ ν φ : Type} : Function.Injective (independent_pair_structure.embed_option_sigma (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [independent_pair_structure.embed_option_sigma]

def option_sum_injection {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → independent_pair_structure ι φ ⊕ non_indep_bounded_is_small ζ φ
  | none => .inl (independent_pair_structure.mk_n_pair f s)
  | some i => .inr (some (f, s, i))

theorem option_sum_injection_injective {ι ζ φ : Type} (s : Bool) (f : φ) : Function.Injective (option_sum_injection (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [option_sum_injection]

section subalgebra_extension_existence
variable (p K n) {ι ζ φ : Type} [Fintype φ]

def witt_poly_sum_with_pull (j : Fin 4) (s : Bool) (R' : φ → witt_mv_polynomial K n (Option ζ)) : witt_mv_polynomial K n (independent_pair_structure ι φ ⊕ non_indep_bounded_is_small ζ φ) :=
  ∑ f, witt_vector_coefficient_power p K n (.inl (.inr (.inl (f, j)))) * pull p K n (option_sum_injection s f) (R' f)

def witt_poly_special_term (R' : φ → witt_mv_polynomial K n (Option ζ)) : witt_mv_polynomial K n (independent_pair_structure ι φ ⊕ non_indep_bounded_is_small ζ φ) :=
  witt_vector_coefficient_power p K n (.inl (.inr (.inr 1))) * witt_poly_sum_with_pull p K n 2 true R'

def witt_poly_combined_term (R' : φ → witt_mv_polynomial K n (Option ζ)) : witt_mv_polynomial K n (independent_pair_structure ι φ ⊕ non_indep_bounded_is_small ζ φ) :=
  witt_poly_sum_with_pull p K n 3 false R' + witt_vector_coefficient_power p K n (.inr none) * witt_poly_sum_with_pull p K n 2 true R'

def witt_poly_coefficient_pullback {γ σ ν : Type} (c' : Option γ → WittVector p K) (cof : MvPolynomial (Option γ ⊕ independent_pair_structure (σ ⊕ ν) φ) ℤ)
    (A' : witt_mv_polynomial K n (Option σ)) : witt_mv_polynomial K n (independent_pair_structure (σ ⊕ ν) φ) :=
  (witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n independent_pair_structure.embed_option_sigma A'
end subalgebra_extension_existence

end bounded_height_framework.V.number_field_p_adic_transfer.reduction_step_mod_p

namespace bounded_height_framework.V.number_field_p_adic_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V reduction_step_mod_p

open Classical in
theorem input_condition_holds : two_hypotheses_to_reduction_step := by
  intro iterated_exp_properties_hold bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e den cof num hn hW hP
  obtain ⟨n_degree_param, h_exists_6, -⟩ := bound (Option γ) (independent_pair_structure (σ ⊕ ν) φ) cof
  refine ⟨n * k + 2 + n_degree_param, fun p _ c' c hc m Q A R h h0 he scaled_eval_bound h_coeff_bounded τ s s' hs hτ k'' hk'' => ?_⟩
  obtain ⟨-, -, -, pullback_pos_def_instance, h_eval_lift_zero⟩ := iterated_exp_properties_hold p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
  choose R' hR' using fun i f => h_eval_lift_zero k (R i f) hn ((h_coeff_bounded i).2 f).1
  choose A' hA' using fun i => h_eval_lift_zero k (A i) hn (h_coeff_bounded i).1
  have hk : ((n * k + 2 + n_degree_param : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ n_degree_param := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_pull_in_set : ∀ i f b, pull p _ n (option_sum_injection (ι := σ ⊕ ν) b f) (R' i f) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (pullback_pos_def_instance _ (option_sum_injection_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (hR' i f).1)
  have h_sum_bound_9 : ∀ i j b, witt_poly_sum_with_pull p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_unit_ball hn _) (h_pull_in_set i f b)
  have h_pull : ∀ i f, pull p _ n (option_sum_injection (ι := σ ⊕ ν) true f) (R' i f) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (pullback_pos_def_instance _ (option_sum_injection_injective true f)).1 τ _ _ (ball_weight_bound (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
      (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ) S),
      (witt_eval_hom_witt_vector_polynomial_idioms p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, witt_eval_hom_witt_vector_polynomial_idioms p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        witt_eval_hom_witt_vector_polynomial_idioms p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_poly_special_term p _ n (R' i) -
        witt_vector_coefficient_power p _ n (.inl (.inr (.inr 0))) * witt_poly_combined_term p _ n (R' i)) = 0) ∧
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_denominator_power p _ n (β := non_indep_bounded_is_small ζ φ) (specialize c' den) *
          map_stab p _ _ (rename (fun s => Sum.inl (independent_pair_structure.embed_option_sigma s)) (weighted_homogenize e h)) -
        ∑ i, pull p _ n Sum.inl (witt_poly_coefficient_pullback p _ n c' cof (A' i)) * witt_poly_special_term p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
    simp only [specialize_commutes_with_map_witt_vector_ghost_component_ball_bounds] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c' g) with imag_lower_bound
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g) with hcc
    have hden : IsUnit (ring_hom_from_pq cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨left_inv_2, h_norm_inv_eq_one⟩ := hN.exists_left_inv
    have h_unit_eq_one : left_inv_2 * x (.inl (.inl none)) = 1 := h_norm_inv_eq_one
    set t : σ ⊕ ν → WittVector p S := fun l => left_inv_2 * x (.inl (.inl (some l))) with h_t_def
    have h_sum_bound_7 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_unit_eq_one
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -ring_hom_from_pq cc t (𝒜.W.coeff 0) with witt_vector_def
    have hΘ : poly_eval_via_split_hom cc t Θ 𝒜.W = 0 := by
      rw [poly_eval_via_split_hom, 𝒜.monic.eq_X_add_C hW]
      simp [witt_vector_def]
    obtain ⟨hunit, fiber_product_construction, h_aeval_eq_zero⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_sum_bound_7 ht hΘ
    obtain ⟨-, -, hD, hB, norm_sq_eq_x, -, -⟩ := hunit.1 hden
    obtain ⟨hz, fourier_parity⟩ := (h_aeval_eq_zero hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz fourier_parity fiber_product_construction norm_sq_eq_x
    obtain ⟨h_derivation, witt_vector_unit_2⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) =
        witt_frobenius_coeff_map p n S (h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.β f)) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((h_coeff_bounded i).2 f).2 S t Θ _ _ (witt_vector_unit_zeroth_coeff_nonzero hD) hΘ
        (fun j => mul_assoc_of_left_inverse witt_vector_unit_2 _) (mul_assoc_of_left_inverse witt_vector_unit_2 _)
    have aeval_eq_3 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (independent_pair_structure.mk_n_pair f b)) * (h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination h_derivation * hz f b j - x (.inr (some (f, b, j))) * witt_vector_unit_2
    have mul_inv_cancel_3 : ∀ i f b, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection b f) (R' i f)) =
        witt_frobenius_coeff_map p n S (x (.inl (independent_pair_structure.mk_n_pair f b))) ^ (n * k) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(pullback_pos_def_instance _ (option_sum_injection_injective b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ option_sum_injection b f) _ (witt_vector_unit_zeroth_coeff_nonzero (norm_sq_eq_x f b)) (fun j => aeval_eq_3 f b j)
    have hd : witt_frobenius_coeff_map p n S h_derivation * witt_frobenius_coeff_map p n S (ring_hom_from_pq cc t 𝒜.D) = 1 := by
      rw [← map_mul, witt_vector_unit_2, map_one]
    have weighted_summable_submodule : ∀ i f b, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection b f) (R' i f)) *
        witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) = witt_frobenius_coeff_map p n S (x (.inl (independent_pair_structure.mk_n_pair f b))) ^ (n * k) *
          witt_frobenius_coeff_map p n S (ring_hom_from_pq cc t 𝒜.D) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) := fun i f b => by
      rw [mul_inv_cancel_3, hQ i f, map_mul]
      linear_combination -(witt_frobenius_coeff_map p n S (x (.inl (independent_pair_structure.mk_n_pair f b))) ^ (n * k) *
        witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * poly_eval_via_split_hom cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, witt_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection b f) (R' i f))) *
          ∏ f, witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) =
        witt_frobenius_coeff_map p n S (weighted_sum_expression_number_field_p_adic_transfer (n * k) (x ∘ Sum.inl) (ring_hom_from_pq cc t 𝒜.D) (fun f => poly_eval_via_split_hom cc t Θ (𝒜.β f)) j b) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [weighted_sum_expression_number_field_p_adic_transfer, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (witt_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f'))) * weighted_summable_submodule i f b
    have H_product_rule : ∏ f, witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (witt_frobenius_coeff_map p n S)).ne_zero
    have hj_bound := congrArg (witt_frobenius_coeff_map p n S) fourier_parity
    have fiber_product_exists := congrArg (witt_frobenius_coeff_map p n S) fiber_product_construction
    simp only [map_mul, map_add, map_pow, map_prod] at hj_bound fiber_product_exists
    have h_forall_alg : ∀ i (j : Fin 4) b, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_poly_sum_with_pull p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, witt_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection b f) (R' i f)) := fun i j b => by
      simp only [witt_poly_sum_with_pull, map_sum, map_mul, ev_ghost_component hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, witt_poly_special_term, witt_poly_combined_term, map_mul, map_add, map_mul, h_forall_alg, h_forall_alg, ev_ghost_component hn,
        ev_ghost_component hn, ev_ghost_component hn]
      refine (mul_left_inj' H_product_rule).1 ?_
      rw [zero_mul]
      linear_combination witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 0)))) * witt_frobenius_coeff_map p n S (x (.inr none)) * hL i 2 true +
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) * hj_bound
    ·
      have ev_witt_denom_eq : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_denominator_power p _ n (β := non_indep_bounded_is_small ζ φ) (specialize c' den)) =
          witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) den) := by
        rw [witt_denominator_power, map_pow, eval_commutes_with_reindex hn Sum.inl, specialize_commutes_with_map_witt_vector_ghost_component_ball_bounds]
        rfl
      have b_is_homogeneous := ev_coeff_zero_pow (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn (fun l => t (.inl l)) h
      have eval_independent_pair : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ => n) x
          (map_stab p _ _ (rename (fun s => Sum.inl (independent_pair_structure.embed_option_sigma s)) (weighted_homogenize e h))) =
          witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) := by
        rw [ev_coeff_zero_pow hn, aeval_rename, aeval_homogenize_preserved he _ (fun l => witt_frobenius_coeff_map p n S (t (.inl l))) (fun l => by
          show witt_frobenius_coeff_map p n S (x (.inl (.inl (some (.inl l))))) =
            witt_frobenius_coeff_map p n S (x (.inl (.inl none))) * witt_frobenius_coeff_map p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← b_is_homogeneous, scaled_eval_bound, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n Sum.inl (witt_poly_coefficient_pullback p _ n c' cof (A' i))) =
          witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) cof) * (witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(pullback_pos_def_instance _ Sum.inl_injective).2.2.1, witt_poly_coefficient_pullback, map_mul, map_pow,
          eval_commutes_with_reindex hn (fun a => a), (pullback_pos_def_instance _ injective_witt_vector_ghost_component_ball_bounds).2.2.1, specialize_commutes_with_map_witt_vector_ghost_component_ball_bounds,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ independent_pair_structure.embed_option_sigma) (fun l => t (.inl l)) (witt_vector_unit_zeroth_coeff_nonzero hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, ev_witt_denom_eq, eval_independent_pair, map_sum]
      simp only [map_mul, hAv, witt_poly_special_term, ev_ghost_component hn, h_forall_alg]
      refine (mul_left_inj' H_product_rule).1 ?_
      rw [zero_mul]
      have hs : (∑ i, witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) cof) * (witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i)) * (witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, witt_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (pull p _ n (option_sum_injection true f) (R' i f)))) *
            ∏ f, witt_frobenius_coeff_map p n S (poly_eval_via_split_hom cc t Θ (𝒜.β f)) =
          witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) cof) * witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
            witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) * witt_frobenius_coeff_map p n S (weighted_sum_expression_number_field_p_adic_transfer (n * k) (x ∘ Sum.inl)
              (ring_hom_from_pq cc t 𝒜.D) (fun f => poly_eval_via_split_hom cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (witt_frobenius_coeff_map p n S (ring_hom_from_pq cS (x ∘ Sum.inl) cof) * witt_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) * witt_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i)) * fiber_product_exists - hs
  refine ⟨m, fun i => witt_poly_special_term p _ n (R' i), fun i => witt_poly_combined_term p _ n (R' i),
    fun i => witt_poly_coefficient_pullback p _ n c' cof (A' i), weighted_homogenize e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    homogenize_nonzero_witt_vector_ghost_component_ball_bounds he h0, homogenize_is_homogeneous_witt_vector_ghost_component_ball_bounds he,
    rational_function_vanishes fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_weighted_ball hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_valuation_set_graded_ideal_witt_constructions_2 (membership_monotone_in_upper_bound (ghost_component_in_weighted_ball hn τ _) (hτ f).2.1) (h_pull i f))) (le_of_eq ?_)
    ring
  · exact membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_unit_ball hn _) (h_sum_bound_9 i 2 true)) (by linarith)
  · exact add_mem (membership_monotone_in_upper_bound (h_sum_bound_9 i 3 false) (by linarith))
      (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_unit_ball hn _) (h_sum_bound_9 i 2 true)) (by linarith))
  · refine membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (constant_coeff_ghost_bound hn _)
      ((pullback_pos_def_instance _ injective_witt_vector_ghost_component_ball_bounds).1 1 _ _ (by rw [Pi.one_comp]; exact weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (hA' i).1))) ?_
    have := h_exists_6 (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ n_degree_param := by exact_mod_cast this
    linarith
  · exact rational_function_vanishes fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end bounded_height_framework.V.number_field_p_adic_transfer
