import Proofs.witt_filtration_submodule
import Proofs.witt_frobenius_coeff
import Proofs.specialize_map_norm_bounds
import Proofs.weight_submodule_monotone
import Proofs.basis_existence_good_poly
import Proofs.weight_filtration_properties

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open number_field_height_closure (witt_polynomial_ring witt_eval_hom_number_field_height_closure witt_poly_algebra_map witt_poly_invertibility_element witt_divisibility_property)

section entropy_method_data

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private def wit_witt_vector_index {ι : Type} (hn : 0 < n) (l : ι) : tree_node_tree_pullback_submodule fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
private theorem coeff_zero_of_witt_vector_polynomial_bounds_2 {ι : Type} (hn : 0 < n) (l : ι) :
    (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 = X (wit_witt_vector_index hn l) := by
  simp [teichm_ller_lift, hn, wit_witt_vector_index]

omit [Fact p.Prime] in
private theorem ev_ghost_coeff_zero {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : witt_vector_family p ι S) (l : ι) : ev K _ x ((teichm_ller_lift p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [coeff_zero_of_witt_vector_polynomial_bounds_2 hn]
  exact ev_witt_X_is_coeff (K := K) x _

theorem ev_ghost_component_poly {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n)
    (x : witt_vector_family p ι S) (l : ι) : ev K _ x (coeff_zero_pow_frobenius p K n l) = witt_vector_frobenius_coeff_map p n S (x l) := by
  rw [coeff_zero_pow_frobenius, map_pow, ev_ghost_coeff_zero hn, witt_frobenius_coeff_eq_pow]

theorem ghost_component_in_weighted_ball {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    coeff_zero_pow_frobenius p K n l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [coeff_zero_pow_frobenius, coeff_zero_of_witt_vector_polynomial_bounds_2 hn, X_pow_eq_monomial]
  refine mem_closed_sublevel_iff.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), field_extension_degree, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [monomial_weight, wit_witt_vector_index, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem ghost_component_in_filter {ι : Type} (hn : 0 < n) (l : ι) :
    coeff_zero_pow_frobenius p K n l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 1 :=
  ghost_component_in_weighted_ball hn 1 l

theorem filter_bound_with_weight {ι : Type} {ω : ι → ℝ} {A : witt_polynomial_ring K n ι} {c t₀ : ℝ}
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ weight_eq_submodule p _ K 1 c) : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (t₀ * c) := by
  refine weight_submodule_polynomial_decomposition.ball_monotone_membership (ω' := fun _ => t₀) hω le_rfl
    (mem_closed_sublevel_iff.2 fun a ha => le_of_eq ?_)
  rw [← mem_valuation_set_iff_val_eq.1 h a ha]
  simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem ev_map_coeff_zero_commutes {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (e : α → ι) (x : witt_vector_family p ι S) (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((witt_eval_hom_number_field_height_closure p K (fun a => teichm_ller_lift p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (witt_eval_hom_number_field_height_closure p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (witt_eval_hom_number_field_height_closure p K (fun a => teichm_ller_lift p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (witt_eval_hom_number_field_height_closure p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [witt_eval_hom_number_field_height_closure, WittVector.map_coeff]
    · simp [witt_eval_hom_number_field_height_closure, ev_ghost_coeff_zero hn]
  exact DFunLike.congr_fun h F

theorem specialize_commutes_with_map_height_function_properties {γ α S : Type} [CommRing S] [Algebra K S]
    (c : γ → WittVector p K) (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    witt_eval_hom_number_field_height_closure p K x (specialize c F) =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (witt_eval_hom_number_field_height_closure p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [witt_eval_hom_number_field_height_closure, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  exact DFunLike.congr_fun h F

theorem ev_coeff_zero_pow_p_m {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n)
    (x : witt_vector_family p ι S) (h : MvPolynomial ι K) :
    ev K _ x (map_stab p (fun _ : ι => n) K h) = aeval (fun l => witt_vector_frobenius_coeff_map p n S (x l)) h := by
  have : (ev K _ x).comp (map_stab p (fun _ : ι => n) K) = aeval fun l => witt_vector_frobenius_coeff_map p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, map_stab, aeval_X, aeval_X]
    exact ev_ghost_component_poly hn x l
  exact DFunLike.congr_fun this h

theorem coeff_zero_pow_in_ideal [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (witt_eval_hom_number_field_height_closure p K (fun a => teichm_ller_lift p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (witt_eval_hom_number_field_height_closure p K (fun a => teichm_ller_lift p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((witt_vector_frobenius_coeff_map p n (witt_polynomial_ring K n α)).comp
          (WittVector.map (algebraMap K (witt_polynomial_ring K n α))))
        (fun a => coeff_zero_pow_frobenius p K n a) F := by
    rw [← witt_frobenius_coeff_eq_pow, witt_eval_hom_number_field_height_closure, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((witt_vector_frobenius_coeff_map p n (witt_polynomial_ring K n α)).comp
      (WittVector.map (algebraMap K (witt_polynomial_ring K n α)))) (F.coeff a) =
        C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [witt_frobenius_coeff_eq_pow, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (ball_monotonicity
    (multivariate_polynomial_homogeneous.graded_ideal_witt_constructions.product_in_valued_set _ _ (fun l => (a l : ℝ) * 1)
      fun l _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_filter hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

end entropy_method_data

section Homogenize

variable {K : Type} [Field K] {σ : Type}

def homogenize_from_univariate (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

private theorem support_degree_le_total_degree_height_function_properties {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ} (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem homogenization_is_homogeneous_height_function_properties {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) : (homogenize_from_univariate e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := support_degree_le_total_degree_height_function_properties he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aeval_weighted_eval_identity {S : Type} [CommRing S] [Algebra K S] {e : ℕ}
    {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S)
    (hx : ∀ l, x (some l) = x none * t l) : aeval x (homogenize_from_univariate e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [homogenize_from_univariate, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := support_degree_le_total_degree_height_function_properties he ha
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
    Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem homogenization_nonzero {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    (h0 : h ≠ 0) : homogenize_from_univariate e h ≠ 0 := by
  intro H
  have := aeval_weighted_eval_identity (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
    (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm

end Homogenize

section System

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem division_criterion_for_filtration {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : witt_polynomial_ring K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : witt_vector_family p (α ⊕ β) S),
      (witt_eval_hom_number_field_height_closure p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, witt_eval_hom_number_field_height_closure p K (x ∘ Sum.inl) den * x (.inr l) =
        witt_eval_hom_number_field_height_closure p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    witt_divisibility_property p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have is_unit_preserved_under_ring_map : ∀ F, witt_eval_hom_number_field_height_closure p K (witt_vector_family.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (witt_eval_hom_number_field_height_closure p K (x ∘ Sum.inl) F) := by
    intro F
    have : witt_eval_hom_number_field_height_closure p K (witt_vector_family.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (witt_eval_hom_number_field_height_closure p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [witt_eval_hom_number_field_height_closure, WittVector.map_coeff]
      · simp [witt_eval_hom_number_field_height_closure, witt_vector_family.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (witt_vector_family.map (j : S →+* AlgebraicClosure S) x)
    (by rw [is_unit_preserved_under_ring_map, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map, ← hrel l, map_mul]; rfl)
  rw [← ev_map_commute] at key
  exact hj (by rw [key, map_zero])

theorem left_inverse_mul_cancel {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem unit_witt_vector_zero_coeff_nonzero_height_function_properties {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem some_map_injective {σ ν φ : Type} :
    Function.Injective (secondary_index_type.witt_index_singleton (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [secondary_index_type.witt_index_singleton]

def option_sum_coeval {ι ζ φ : Type} (s : Bool) (f : φ) :
    Option ζ → secondary_index_type ι φ ⊕ numerator_index_type_height_function_properties ζ φ
  | none => .inl (secondary_index_type.secondary_index_pair f s)
  | some i => .inr (some (f, s, i))

theorem option_sum_coeval_injective {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (option_sum_coeval (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [option_sum_coeval]

variable (p K n) {ι ζ φ : Type} [Fintype φ]

def weighted_sum_with_index (j : Fin 4) (s : Bool) (R' : φ → witt_polynomial_ring K n (Option ζ)) :
    witt_polynomial_ring K n (secondary_index_type ι φ ⊕ numerator_index_type_height_function_properties ζ φ) :=
  ∑ f, coeff_zero_pow_frobenius p K n (.inl (.inr (.inl (f, j)))) * witt_poly_algebra_map p K n (option_sum_coeval s f) (R' f)

def scaled_weighted_sum_j2 (R' : φ → witt_polynomial_ring K n (Option ζ)) :
    witt_polynomial_ring K n (secondary_index_type ι φ ⊕ numerator_index_type_height_function_properties ζ φ) :=
  coeff_zero_pow_frobenius p K n (.inl (.inr (.inr 1))) * weighted_sum_with_index p K n 2 true R'

def combined_weighted_sum (R' : φ → witt_polynomial_ring K n (Option ζ)) :
    witt_polynomial_ring K n (secondary_index_type ι φ ⊕ numerator_index_type_height_function_properties ζ φ) :=
  weighted_sum_with_index p K n 3 false R' + coeff_zero_pow_frobenius p K n (.inr none) * weighted_sum_with_index p K n 2 true R'

def coeff_power_times_vmap {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ secondary_index_type (σ ⊕ ν) φ) ℤ) (A' : witt_polynomial_ring K n (Option σ)) :
    witt_polynomial_ring K n (secondary_index_type (σ ⊕ ν) φ) :=
  (witt_eval_hom_number_field_height_closure p K (fun a => teichm_ller_lift p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    witt_poly_algebra_map p K n secondary_index_type.witt_index_singleton A'

end System

theorem main_inequality_bound_height_function_properties {γ σ ν ζ φ : Type} [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ secondary_index_type (σ ⊕ ν) φ) ℤ)
    (num : numerator_index_type_height_function_properties ζ φ → MvPolynomial (Option γ ⊕ secondary_index_type (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : unit_equivalence_and_divisibility_condition 𝒜 (n * k) e den cof num) :
    ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), (∀ g, c' (some g) = c' none * c g) →
      ∀ (m : ℕ) (Q A : Fin m → witt_polynomial_ring (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n σ)
        (R : Fin m → φ → witt_polynomial_ring (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ζ) (h : MvPolynomial σ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
        h ≠ 0 → h.totalDegree ≤ e → map_stab p _ _ h = ∑ i, A i * Q i →
      (∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
        ∀ f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ 𝒜.witte_vector_evaluation_identity p n c f (Q i) (R i f)) →
      ∀ (τ : secondary_index_type (σ ⊕ ν) φ ⊕ numerator_index_type_height_function_properties ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
        (∀ f, τ (.inl (secondary_index_type.secondary_index_pair f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
          ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ k', finite_family_existence_condition p _ n (specialize c' den) (fun l => specialize c' (num l))
        secondary_index_type.witt_index_singleton (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e
        k'' := by
  classical
  obtain ⟨n_degree_param, h_exists_4, -⟩ := specialized_poly_coeff_bound (Option γ) (secondary_index_type (σ ⊕ ν) φ) cof
  refine ⟨n * k + 2 + n_degree_param, fun p _ c' c hc m Q A R h h0 he scaled_eval_bound_2 h_coeff_bounded_2 τ s s' hs hτ k'' hk'' => ?_⟩
  obtain ⟨-, -, -, pullback_pos_def_instance, h_eval_lift_zero⟩ := main_result_19 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
  choose R' hR' using fun i f => h_eval_lift_zero k (R i f) hn ((h_coeff_bounded_2 i).2 f).1
  choose A' hA' using fun i => h_eval_lift_zero k (A i) hn (h_coeff_bounded_2 i).1
  have hk : ((n * k + 2 + n_degree_param : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ n_degree_param := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_pull_in_set : ∀ i f b, witt_poly_algebra_map p _ n (option_sum_coeval (ι := σ ⊕ ν) b f) (R' i f) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (pullback_pos_def_instance _ (option_sum_coeval_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (hR' i f).1)
  have h_sum_bound_11 : ∀ i j b, weighted_sum_with_index p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_filter hn _) (h_pull_in_set i f b)
  have h_pull : ∀ i f, witt_poly_algebra_map p _ n (option_sum_coeval (ι := σ ⊕ ν) true f) (R' i f) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (pullback_pos_def_instance _ (option_sum_coeval_injective true f)).1 τ _ _ (filter_bound_with_weight (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
      (x : witt_vector_family p (secondary_index_type (σ ⊕ ν) φ ⊕ numerator_index_type_height_function_properties ζ φ) S),
      (witt_eval_hom_number_field_height_closure p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, witt_eval_hom_number_field_height_closure p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        witt_eval_hom_number_field_height_closure p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (scaled_weighted_sum_j2 p _ n (R' i) -
        coeff_zero_pow_frobenius p _ n (.inl (.inr (.inr 0))) * combined_weighted_sum p _ n (R' i)) = 0) ∧
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_poly_invertibility_element p _ n (β := numerator_index_type_height_function_properties ζ φ) (specialize c' den) *
          map_stab p _ _ (rename (fun s => Sum.inl (secondary_index_type.witt_index_singleton s)) (homogenize_from_univariate e h)) -
        ∑ i, witt_poly_algebra_map p _ n Sum.inl (coeff_power_times_vmap p _ n c' cof (A' i)) * scaled_weighted_sum_j2 p _ n (R' i)) =
        0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
    simp only [specialize_commutes_with_map_height_function_properties] at h0 hrel
    set cS : Option γ → WittVector p S :=
      fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c' g)
    set cc : γ → WittVector p S :=
      fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
    have hden : IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨left_inv_2, h_norm_inv_eq_one⟩ := hN.exists_left_inv
    have h_unit_eq_one : left_inv_2 * x (.inl (.inl none)) = 1 := h_norm_inv_eq_one
    set t : σ ⊕ ν → WittVector p S := fun l => left_inv_2 * x (.inl (.inl (some l)))
    have h_sum_bound_9 : ∀ g, cS (some g) = cS none * cc g := fun g => by
      simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_unit_eq_one
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cc t (𝒜.W.coeff 0) with witt_vector_def
    have hΘ : polynomial_eval_via_hom cc t Θ 𝒜.W = 0 := by
      rw [polynomial_eval_via_hom, 𝒜.monic.eq_X_add_C hW]
      simp [witt_vector_def]
    obtain ⟨hunit, fiber_product_construction, h_aeval_eq_zero⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_sum_bound_9 ht hΘ
    obtain ⟨-, -, hD, hB, norm_sq_eq_x, -, -⟩ := hunit.1 hden
    obtain ⟨hz, fourier_parity⟩ := (h_aeval_eq_zero hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz fourier_parity fiber_product_construction norm_sq_eq_x
    obtain ⟨h_derivation, witt_vector_unit_2⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) =
        witt_vector_frobenius_coeff_map p n S (h_derivation * polynomial_eval_via_hom cc t Θ (𝒜.β f)) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _
              (fun j => h_derivation * polynomial_eval_via_hom cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((h_coeff_bounded_2 i).2 f).2 S t Θ _ _ (unit_witt_vector_zero_coeff_nonzero_height_function_properties hD) hΘ
        (fun j => left_inverse_mul_cancel witt_vector_unit_2 _) (left_inverse_mul_cancel witt_vector_unit_2 _)
    have aeval_eq_2 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (secondary_index_type.secondary_index_pair f b)) * (h_derivation * polynomial_eval_via_hom cc t Θ (𝒜.z f j)) :=
            fun f b j => by
      linear_combination h_derivation * hz f b j - x (.inr (some (f, b, j))) * witt_vector_unit_2
    have mul_inv_cancel_2 : ∀ i f b, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_poly_algebra_map p _ n (option_sum_coeval b f) (R' i f)) =
        witt_vector_frobenius_coeff_map p n S (x (.inl (secondary_index_type.secondary_index_pair f b))) ^ (n * k) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * polynomial_eval_via_hom cc t Θ (𝒜.z f j)) (R i f) :=
      fun i f b => by
      rw [(pullback_pos_def_instance _ (option_sum_coeval_injective b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ option_sum_coeval b f) _ (unit_witt_vector_zero_coeff_nonzero_height_function_properties (norm_sq_eq_x f b))
        (fun j => aeval_eq_2 f b j)
    have hd : witt_vector_frobenius_coeff_map p n S h_derivation * witt_vector_frobenius_coeff_map p n S (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cc t 𝒜.D) = 1 := by
      rw [← map_mul, witt_vector_unit_2, map_one]
    have weighted_summable_submodule : ∀ i f b, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_poly_algebra_map p _ n (option_sum_coeval b f) (R' i f)) *
        witt_vector_frobenius_coeff_map p n S (polynomial_eval_via_hom cc t Θ (𝒜.β f)) =
          witt_vector_frobenius_coeff_map p n S (x (.inl (secondary_index_type.secondary_index_pair f b))) ^ (n * k) *
          witt_vector_frobenius_coeff_map p n S (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cc t 𝒜.D) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _
              (fun l => t (.inl l)) (Q i) :=
      fun i f b => by
      rw [mul_inv_cancel_2, hQ i f, map_mul]
      linear_combination -(witt_vector_frobenius_coeff_map p n S (x (.inl (secondary_index_type.secondary_index_pair f b))) ^ (n * k) *
        witt_vector_frobenius_coeff_map p n S (polynomial_eval_via_hom cc t Θ (𝒜.β f)) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => h_derivation * polynomial_eval_via_hom cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_poly_algebra_map p _ n (option_sum_coeval b f) (R' i f))) *
          ∏ f, witt_vector_frobenius_coeff_map p n S (polynomial_eval_via_hom cc t Θ (𝒜.β f)) =
        witt_vector_frobenius_coeff_map p n S (weighted_sum_expression_height_function_properties (n * k) (x ∘ Sum.inl) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cc t 𝒜.D)
          (fun f => polynomial_eval_via_hom cc t Θ (𝒜.β f)) j b) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [weighted_sum_expression_height_function_properties, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
        Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, witt_vector_frobenius_coeff_map p n S (polynomial_eval_via_hom cc t Θ (𝒜.β f'))) * weighted_summable_submodule i f b
    have H_product_rule : ∏ f, witt_vector_frobenius_coeff_map p n S (polynomial_eval_via_hom cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (witt_vector_frobenius_coeff_map p n S)).ne_zero
    have hj_bound := congrArg (witt_vector_frobenius_coeff_map p n S) fourier_parity
    have fiber_product_exists := congrArg (witt_vector_frobenius_coeff_map p n S) fiber_product_construction
    simp only [map_mul, map_add, map_pow, map_prod] at hj_bound fiber_product_exists
    have h_forall_alg : ∀ i (j : Fin 4) b,
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (weighted_sum_with_index p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_poly_algebra_map p _ n (option_sum_coeval b f) (R' i f)) :=
              fun i j b => by
      simp only [weighted_sum_with_index, map_sum, map_mul, ev_ghost_component_poly hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, scaled_weighted_sum_j2, combined_weighted_sum, map_mul, map_add, map_mul, h_forall_alg, h_forall_alg,
        ev_ghost_component_poly hn, ev_ghost_component_poly hn, ev_ghost_component_poly hn]
      refine (mul_left_inj' H_product_rule).1 ?_
      rw [zero_mul]
      linear_combination witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inr 0)))) * witt_vector_frobenius_coeff_map p n S (x (.inr none)) * hL i 2 true +
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) * hj_bound
    ·
      have ev_witt_denom_eq : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x
          (witt_poly_invertibility_element p _ n (β := numerator_index_type_height_function_properties ζ φ) (specialize c' den)) =
          witt_vector_frobenius_coeff_map p n S (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (x ∘ Sum.inl) den) := by
        rw [witt_poly_invertibility_element, map_pow, ev_map_coeff_zero_commutes hn Sum.inl,
            specialize_commutes_with_map_height_function_properties]
        rfl
      have b_is_homogeneous := ev_coeff_zero_pow_p_m (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn (fun l => t (.inl l)) h
      have eval_independent_pair : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : secondary_index_type (σ ⊕ ν) φ ⊕ numerator_index_type_height_function_properties ζ φ => n) x
          (map_stab p _ _ (rename (fun s => Sum.inl (secondary_index_type.witt_index_singleton s)) (homogenize_from_univariate e h))) =
          witt_vector_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ e *
            ∑ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) *
              ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) := by
        rw [ev_coeff_zero_pow_p_m hn, aeval_rename, aeval_weighted_eval_identity he _ (fun l => witt_vector_frobenius_coeff_map p n S (t (.inl l)))
          (fun l => by
            change witt_vector_frobenius_coeff_map p n S (x (.inl (.inl (some (.inl l))))) =
              witt_vector_frobenius_coeff_map p n S (x (.inl (.inl none))) * witt_vector_frobenius_coeff_map p n S (t (.inl l))
            rw [ht', map_mul])]
        rw [← b_is_homogeneous, scaled_eval_bound_2, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x
          (witt_poly_algebra_map p _ n Sum.inl (coeff_power_times_vmap p _ n c' cof (A' i))) =
          witt_vector_frobenius_coeff_map p n S (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (x ∘ Sum.inl) cof) *
            (witt_vector_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
              ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(pullback_pos_def_instance _ Sum.inl_injective).2.2.1, coeff_power_times_vmap, map_mul, map_pow,
          ev_map_coeff_zero_commutes hn (fun a => a), (pullback_pos_def_instance _ some_map_injective).2.2.1,
          specialize_commutes_with_map_height_function_properties, (hA' i).2.2 S ((x ∘ Sum.inl) ∘ secondary_index_type.witt_index_singleton)
            (fun l => t (.inl l)) (unit_witt_vector_zero_coeff_nonzero_height_function_properties hN) (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, ev_witt_denom_eq, eval_independent_pair, map_sum]
      simp only [map_mul, hAv, scaled_weighted_sum_j2, ev_ghost_component_poly hn, h_forall_alg]
      refine (mul_left_inj' H_product_rule).1 ?_
      rw [zero_mul]
      have hs : (∑ i, witt_vector_frobenius_coeff_map p n S (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (x ∘ Sum.inl) cof) *
            (witt_vector_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
              ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i)) *
            (witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_poly_algebra_map p _ n (option_sum_coeval true f) (R' i f)))) *
            ∏ f, witt_vector_frobenius_coeff_map p n S (polynomial_eval_via_hom cc t Θ (𝒜.β f)) =
          witt_vector_frobenius_coeff_map p n S (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (x ∘ Sum.inl) cof) * witt_vector_frobenius_coeff_map p n S (x (.inl (.inl none))) ^
            (n * k) * witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1)))) *
            witt_vector_frobenius_coeff_map p n S (weighted_sum_expression_height_function_properties (n * k) (x ∘ Sum.inl) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cc t 𝒜.D)
              (fun f => polynomial_eval_via_hom cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) *
              ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (witt_vector_frobenius_coeff_map p n S (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS (x ∘ Sum.inl) cof) *
          witt_vector_frobenius_coeff_map p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) *
          witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (A i) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t (.inl l)) (Q i)) * fiber_product_exists - hs
  refine ⟨m, fun i => scaled_weighted_sum_j2 p _ n (R' i), fun i => combined_weighted_sum p _ n (R' i),
    fun i => coeff_power_times_vmap p _ n c' cof (A' i), homogenize_from_univariate e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    homogenization_nonzero he h0, homogenization_is_homogeneous_height_function_properties he,
    division_criterion_for_filtration fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_weighted_ball hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ball_monotonicity (ghost_component_in_weighted_ball hn τ _) (hτ f).2.1) (h_pull i f))) (le_of_eq ?_)
    ring
  · exact ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_filter hn _) (h_sum_bound_11 i 2 true)) (by linarith)
  · exact add_mem (ball_monotonicity (h_sum_bound_11 i 3 false) (by linarith))
      (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_filter hn _) (h_sum_bound_11 i 2 true)) (by linarith))
  · refine ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (coeff_zero_pow_in_ideal hn _)
      ((pullback_pos_def_instance _ some_map_injective).1 1 _ _ (by
        rw [Pi.one_comp]; exact weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (hA' i).1))) ?_
    have := h_exists_4 (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ n_degree_param := by exact_mod_cast this
    linarith
  · exact division_criterion_for_filtration fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer
