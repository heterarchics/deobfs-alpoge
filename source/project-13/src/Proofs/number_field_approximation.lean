import Proofs.aux_data_witt_evaluation
import Proofs.valuation_rigidity_diophantine
import Proofs.weight_submodule_monotone

section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def submodule_approximation_condition_number_field_p_adic_transfer_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (witt_mv_polynomial K n (α ⊕ β)), 𝒳 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧ 𝒳 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 k,
        denominator_power_element p K n den ^ E * (Q - localized_power p K n u ^ a * B) ∈
      evaluation_submodule_bounded_height_framework p K n k (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      denominator_power_element p K n den ^ E * map_stab p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ evaluation_submodule_bounded_height_framework p K n k (rel p K n den num)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k

def decomposition_data_divisor_weight_renamings (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → witt_mv_polynomial K n (α ⊕ β)) (A : Fin m → witt_mv_polynomial K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ ∧ P i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧ R i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧ A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧
      vanishing_on_rational_points p K n den num (P i - localized_power p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    vanishing_on_rational_points p K n den num (denominator_power_element p K n den * map_stab p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

structure number_field_data_structure_number_field_p_adic_transfer_3 {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : discr_log_bound_height_bound_monomial_system F ≤ ρ * J
  small : ∀ g, log_house (c g) ≤ ρ * J
  size : ∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ k
  positive_det_nonzero_entry : eval_split_vars_hom c (z ∘ .inl) den ≠ 0
  rel : ∀ l, eval_split_vars_hom c (z ∘ .inl) den * z (.inr l) = eval_split_vars_hom c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ negation_vector M ≤ k * J

def homogeneous_polynomial_vanishing_number_field_p_adic_transfer {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, log_house (H.coeff a) ≤ r) ∧ eval y H = 0

def birational_geometry_bundle_main_estimates_and_descent : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    number_field_data_structure_number_field_p_adic_transfer_3 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤
        a * negation_vector (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      denominator_power_element p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      submodule_approximation_condition_number_field_p_adic_transfer_3 p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def annihilator_existence : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ log_house (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def house_bound_and_subadditive_height : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ discr_log_bound_height_bound_monomial_system F ∧ ∀ x y : 𝓞 F,
  log_house (x * y) ≤ log_house x + log_house y ∧ log_house (x + y) ≤ max (log_house x) (log_house y) + 1 ∧ log_house (-x) = log_house x ∧ 0 ≤ log_house x ∧
  (y ≠ 0 → log_house x ≤ log_house (x * y) + ((finrank ℚ F : ℝ) - 1) * log_house y) ∧ ht (x : F) ≤ log_house x ∧
  negation_vector (Algebra.norm ℤ x) ≤ finrank ℚ F * log_house x ∧
  (x ≠ 0 → negation_vector (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (log_house x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ,
      log_house (n : 𝓞 F) = negation_vector n

abbrev variable_index_type_number_field_p_adic_transfer (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def denominator_constraints {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (variable_index_type_number_field_p_adic_transfer α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev independent_pair_structure (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev non_indep_bounded_is_small (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def independent_pair_structure.pair_with_bool {ι φ : Type} (f : φ) (s : Bool) : independent_pair_structure ι φ :=
  .inr (.inl (f, if s then 1 else 0))
def independent_pair_structure.embed_option_sigma {σ ν φ : Type} (o : Option σ) : independent_pair_structure (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def weighted_sum_product {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : independent_pair_structure ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (independent_pair_structure.pair_with_bool f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def unit_criterion_prop {γ ι ζ φ : Type} [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (num : non_indep_bounded_is_small ζ φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R),
    (IsUnit (eval_split_vars_hom c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → poly_eval_via_split_hom c t Θ 𝒜.W = 0 →
      let D := eval_split_vars_hom c t 𝒜.D
      let β := fun f => poly_eval_via_split_hom c t Θ (𝒜.β f)
      (IsUnit (eval_split_vars_hom c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
          (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (independent_pair_structure.pair_with_bool f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (weighted_sum_product A x D β 2 true)) ∧
      eval_split_vars_hom c' x den * x (.inl none) ^ e * ∏ f, β f =
        eval_split_vars_hom c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * weighted_sum_product A x D β 2 true ∧
      (IsUnit (eval_split_vars_hom c' x den) → ∀ w : non_indep_bounded_is_small ζ φ → R,
          (∀ l, eval_split_vars_hom c' x den * w l = eval_split_vars_hom c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (independent_pair_structure.pair_with_bool f s) * poly_eval_via_split_hom c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * weighted_sum_product A x D β 2 true =
          x (.inr (.inr 0)) * (weighted_sum_product A x D β 3 false + w none * weighted_sum_product A x D β 2 true))

end bounded_height_framework.V.number_field_p_adic_transfer

end

end

section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer.witt_vector_ghost_component_ball_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V

variable {p : ℕ} [Fact p.Prime]

def witt_vector_frobenius_coeff_map (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem witt_frobenius_coeff_formula {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    witt_vector_frobenius_coeff_map p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

def witt_vector_coefficient_power (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : witt_mv_polynomial K n ι :=
  (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

variable {K : Type} [Field K] {n : ℕ}

def witt_poly_var {ι : Type} (hn : 0 < n) (l : ι) : tree_node_tree_pullback_submodule fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem witt_poly_coeff_zero_is_X {ι : Type} (hn : 0 < n) (l : ι) :
    (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 = X (witt_poly_var hn l) := by
  simp [teichm_ller_lift, hn, witt_poly_var]

omit [Fact p.Prime] in
theorem eval_coeff_zero_frobenius {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : tree_lift_data p ι S)
    (l : ι) :
    ev K _ x ((teichm_ller_lift p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [witt_poly_coeff_zero_is_X hn]
  exact ev_coeff_at_X (K := K) x _

theorem eval_ghost_component {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : tree_lift_data p ι S)
    (l : ι) :
    ev K _ x (witt_vector_coefficient_power p K n l) = witt_vector_frobenius_coeff_map p n S (x l) := by
  rw [witt_vector_coefficient_power, map_pow, eval_coeff_zero_frobenius hn, witt_frobenius_coeff_formula]

theorem ghost_component_in_weighted_ball {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    witt_vector_coefficient_power p K n l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [witt_vector_coefficient_power, witt_poly_coeff_zero_is_X hn, X_pow_eq_monomial]
  refine mem_closed_sublevel_iff.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), degree_2, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [monomial_weight, witt_poly_var, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem ghost_component_in_filter {ι : Type} (hn : 0 < n) (l : ι) :
    witt_vector_coefficient_power p K n l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 1 :=
  ghost_component_in_weighted_ball hn 1 l

theorem poly_weight_monotone {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : witt_mv_polynomial K n ι} (h : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω a)
    (hab : a ≤ b) :
    A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω b :=
  mem_closed_sublevel_iff.2 fun c hc => (mem_closed_sublevel_iff.1 h c hc).trans hab

theorem ball_weight_bound {ι : Type} {ω : ι → ℝ} {A : witt_mv_polynomial K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ weight_eq_submodule p _ K 1 c) : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (t₀ * c) := by
  refine weight_submodule_polynomial_decomposition.norm_monotonicity (ω' := fun _ => t₀) hω le_rfl (mem_closed_sublevel_iff.2 fun a ha => le_of_eq ?_)
  rw [← mem_valuation_set_iff_val_eq.1 h a ha]
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem norm_ball_product {ι α : Type} (s : Finset α) (A : α → witt_mv_polynomial K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem eval_coeff_zero_mvar_compose {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι)
    (x : tree_lift_data p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((witt_vector_eval_hom p K (fun a => teichm_ller_lift p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (witt_vector_eval_hom p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (witt_vector_eval_hom p K (fun a => teichm_ller_lift p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (witt_vector_eval_hom p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [witt_vector_eval_hom, WittVector.map_coeff]
    · simp [witt_vector_eval_hom, eval_coeff_zero_frobenius hn]
  exact DFunLike.congr_fun h F

theorem specialize_eq_map_eval {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    witt_vector_eval_hom p K x (specialize c F) = eval_split_vars_hom
        (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (witt_vector_eval_hom p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      eval_split_vars_hom (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [witt_vector_eval_hom, eval_split_vars_hom]
  exact DFunLike.congr_fun h F

theorem eval_witt_poly_as_aeval {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : tree_lift_data p ι S)
    (h : MvPolynomial ι K) : ev K _ x (map_stab p (fun _ : ι => n) K h) =
        aeval (fun l => witt_vector_frobenius_coeff_map p n S (x l)) h := by
  have : (ev K _ x).comp (map_stab p (fun _ : ι => n) K) = aeval fun l => witt_vector_frobenius_coeff_map p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, map_stab, aeval_X, aeval_X]
    show ev K _ x (witt_vector_coefficient_power p K n l) = _
    exact eval_ghost_component hn x l
  exact DFunLike.congr_fun this h

theorem coeff_zero_norm_bound [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (witt_vector_eval_hom p K (fun a => teichm_ller_lift p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (witt_vector_eval_hom p K (fun a => teichm_ller_lift p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((witt_vector_frobenius_coeff_map p n (witt_mv_polynomial K n α)).comp (WittVector.map (algebraMap K (witt_mv_polynomial K n α))))
        (fun a => witt_vector_coefficient_power p K n a) F := by
    rw [← witt_frobenius_coeff_formula, witt_vector_eval_hom, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((witt_vector_frobenius_coeff_map p n (witt_mv_polynomial K n α)).comp (WittVector.map (algebraMap K (witt_mv_polynomial K n α))))
      (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [witt_frobenius_coeff_formula, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (poly_weight_monotone (norm_ball_product _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (ghost_component_in_filter hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

section Homogenize
variable {σ : Type}

def homogenize_linear_map (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

theorem support_degree_le_total {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem is_homogeneous_height_bound_framework_4 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (homogenize_linear_map e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := support_degree_le_total he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aeval_scaled_polynomial {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (homogenize_linear_map e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [homogenize_linear_map, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := support_degree_le_total he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
        Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem scaled_polynomial_nonzero {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    homogenize_linear_map e h ≠ 0 := by
  intro H
  have := aeval_scaled_polynomial (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
      (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize

theorem rational_function_vanishes {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : witt_mv_polynomial K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : tree_lift_data p (α ⊕ β) S),
      (witt_vector_eval_hom p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, witt_vector_eval_hom p K (x ∘ Sum.inl) den * x (.inr l) = witt_vector_eval_hom p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    vanishing_on_rational_points p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have is_unit_preserved_under_ring_map : ∀ F, witt_vector_eval_hom p K (tree_lift_data.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (witt_vector_eval_hom p K (x ∘ Sum.inl) F) := by
    intro F
    have : witt_vector_eval_hom p K (tree_lift_data.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (witt_vector_eval_hom p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [witt_vector_eval_hom, WittVector.map_coeff]
      · simp [witt_vector_eval_hom, tree_lift_data.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (tree_lift_data.map (j : S →+* AlgebraicClosure S) x)
    (by rw [is_unit_preserved_under_ring_map, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map, ← hrel l, map_mul]; rfl)
  rw [← ev_map_commute] at key
  exact hj (by rw [key, map_zero])

theorem left_inverse_mul_cancel {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem unit_witt_vector_coeff_zero_ne_zero {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem pair_encoding_injective_witt_vector_ghost_component_ball_bounds {σ ν φ : Type} :
    Function.Injective (independent_pair_structure.embed_option_sigma (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [independent_pair_structure.embed_option_sigma]

def option_sum_injection {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → independent_pair_structure ι φ ⊕ non_indep_bounded_is_small ζ φ
  | none => .inl (independent_pair_structure.pair_with_bool f s)
  | some i => .inr (some (f, s, i))

theorem option_sum_coeval_injective {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (option_sum_injection (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [option_sum_injection]

section subalgebra_extension_existence
variable (p K n) {ι ζ φ : Type} [Fintype φ]

def sum_pull_inl_inr_inl (j : Fin 4) (s : Bool) (R' : φ → witt_mv_polynomial K n (Option ζ)) :
    witt_mv_polynomial K n (independent_pair_structure ι φ ⊕ non_indep_bounded_is_small ζ φ) :=
  ∑ f, witt_vector_coefficient_power p K n (.inl (.inr (.inl (f, j)))) * pull p K n (option_sum_injection s f) (R' f)

def witt_poly_special_term (R' : φ → witt_mv_polynomial K n (Option ζ)) : witt_mv_polynomial K n (independent_pair_structure ι φ ⊕ non_indep_bounded_is_small ζ φ) :=
  witt_vector_coefficient_power p K n (.inl (.inr (.inr 1))) * sum_pull_inl_inr_inl p K n 2 true R'

def witt_poly_combined_term (R' : φ → witt_mv_polynomial K n (Option ζ)) : witt_mv_polynomial K n (independent_pair_structure ι φ ⊕ non_indep_bounded_is_small ζ φ) :=
  sum_pull_inl_inr_inl p K n 3 false R' + witt_vector_coefficient_power p K n (.inr none) * sum_pull_inl_inr_inl p K n 2 true R'

def coeff_zero_pow_mul_pull {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ independent_pair_structure (σ ⊕ ν) φ) ℤ)
    (A' : witt_mv_polynomial K n (Option σ)) : witt_mv_polynomial K n (independent_pair_structure (σ ⊕ ν) φ) :=
  (witt_vector_eval_hom p K (fun a => teichm_ller_lift p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n independent_pair_structure.embed_option_sigma A'
end subalgebra_extension_existence

end bounded_height_framework.V.number_field_p_adic_transfer.witt_vector_ghost_component_ball_bounds

namespace bounded_height_framework.V.number_field_p_adic_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V witt_vector_ghost_component_ball_bounds

end bounded_height_framework.V.number_field_p_adic_transfer

end

end

section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer
open MvPolynomial

namespace polynomial_divisibility_lift

theorem aeval_sum_var {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    eval_split_vars_hom c x (X v) = Sum.elim c x v := by
  simp [eval_split_vars_hom]

theorem eval_linear_poly_at_neg_coeff_zero {γ ι ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : poly_eval_via_split_hom c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    poly_eval_via_split_hom c t Θ q = eval_split_vars_hom c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = eval_split_vars_hom c t (-𝒜.W.coeff 0) := by
    rw [poly_eval_via_split_hom, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, poly_eval_via_split_hom, Polynomial.eval₂_at_apply]

theorem unit_mul_cancel_eq {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u)
    (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem unit_mul_cancel_eq_extended {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d)
    (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [unit_mul_cancel_eq hd hus hn]
  constructor <;> intro h <;> linear_combination -h

end polynomial_divisibility_lift

end bounded_height_framework.V.number_field_p_adic_transfer

end

end
