module

public import Proofs.indicator_section_extension

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
open Flat (eval_subst_valuation)

variable (F : Flat) {q : ℕ}

abbrev dyadic_partition_structure (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem log_card_dependent_fin {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (dyadic_partition_structure n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun r _ => by simpa using (hn r).ne']
  simp

open Classical in
def option_space_construction (n : Fin q → ℕ) (p₀ : euclidean_plane) (p : Fin q → euclidean_plane) (c : ℝ) : weighted_family (dyadic_partition_structure n) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  mul_fintype := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim p₀ p
  wt _ _ := 0
  kronecker_delta_index := c

variable {n : Fin q → ℕ}

def option_space_sample_fn (p₀ : euclidean_plane) (p : Fin q → euclidean_plane) (c : ℝ) (ω : dyadic_partition_structure n) : ∀ l, (option_space_construction n p₀ p c).X l := Option.rec ω ω

theorem option_space_is_probability (p₀ : euclidean_plane) (p : Fin q → euclidean_plane) (c : ℝ) : is_indicator_function (option_space_construction n p₀ p c) (option_space_sample_fn p₀ p c) := by
  refine indicator_from_conditions (fun ω => ite_eq_left ⟨rfl, fun _ => rfl⟩) fun ω z hz => ?_
  have h : z none = ω ∧ ∀ i, z (some i) = ω i := not_not.1 fun kernel_nonzero => hz (ite_eq_right kernel_nonzero)
  funext l
  rcases l with _ | r
  exacts [h.1, h.2 r]

theorem option_space_cost_equals_c (p₀ : euclidean_plane) (p : Fin q → euclidean_plane) (c : ℝ) (x) : (option_space_construction n p₀ p c).step_integral x = c :=
  (congrArg (· + c) sum_const_zero).trans (zero_add c)

section units
variable {U : Type} [Fintype U] [DecidableEq U]

def val_top_determinant_bound (n : Fin q → ℕ) (y : Fin q → U → euclidean_plane) : flat_instance_indexed_norm_entropy_fiber where
  V := Fin q × U
  X v := Fin (n v.1)
  T x := ∑ ω : dyadic_partition_structure n, haveI := Classical.propDecidable (x = fun v : Fin q × U => ω v.1)
    if x = fun v : Fin q × U => ω v.1 then 1 else 0
  y v := y v.1 v.2
  wt _ _ := 0
  kronecker_delta_index := 0

theorem product_space_is_probability (y : Fin q → U → euclidean_plane) :
    t_is_supported_on_phi_image (val_top_determinant_bound n y) (fun _ : dyadic_partition_structure n => 1) fun ω (v : Fin q × U) => ω v.1 := fun _ => rfl

theorem product_space_cost_zero (y : Fin q → U → euclidean_plane) (x) : (val_top_determinant_bound n y).step_integral x = 0 := (add_zero _).trans sum_const_zero

theorem pair_exponential_formula [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → euclidean_plane) (G : ℝ) :
    (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero M y).ex F G = Real.exp (eval_subst_valuation y * Real.log (Fintype.card M) / G) := by
  have hT : (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero M y).T ≠ 0 := fun h =>
    one_ne_zero ((ite_eq_left fun _ _ => rfl).symm.trans (congrFun h fun _ => Classical.arbitrary M))
  rw [flat_instance_indexed_norm_entropy_fiber.ex, ite_eq_right hT, flat_instance_indexed_norm_entropy_fiber.weight_of_constant_assignment]

theorem empty_index_expectation_one (n : Fin 0 → ℕ) (y : Fin 0 → U → euclidean_plane) {G : ℝ} (hG : 0 < G) : (val_top_determinant_bound n y).ex F G = 1 := by
  have h := (constant_predicate_on_finite_type Unit fun _ : Unit => (0 : euclidean_plane)).sub_reindex_invariant (Equiv.ofUnique (dyadic_partition_structure n) Unit)
  have h_sum_bound_8 : ∀ x, (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero Unit fun _ : Unit => (0 : euclidean_plane)).step_integral x = 0 := fun _ => (add_zero _).trans sum_const_zero
  have h1 := (product_space_is_probability y).mapped_sub h (fun v : Fin 0 × U => v.1.elim0) fun _ =>
    ((product_space_cost_zero y _).trans (h_sum_bound_8 _).symm).le
  have h2 := h.mapped_sub (product_space_is_probability y) (fun _ _ _ _ => rfl) fun _ => ((product_space_cost_zero y _).trans (h_sum_bound_8 _).symm).ge
  rw [le_antisymm (h1.ex_upper_bound_probabilistic_independence_bounds_2 F hG) (h2.ex_upper_bound_probabilistic_independence_bounds_2 F hG), pair_exponential_formula]
  simp

theorem product_expectation_splits [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → euclidean_plane) {G : ℝ} (hG : 0 < G) :
    (val_top_determinant_bound n y).ex F G = (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero (Fin (n 0)) (y 0)).ex F G * (val_top_determinant_bound (Fin.tail n) (Fin.tail y)).ex F G := by
  have h := ((constant_predicate_on_finite_type (Fin (n 0)) (y 0)).mul (product_space_is_probability (n := Fin.tail n) (Fin.tail y))).sub_reindex_invariant
    (Fin.consEquiv fun r => Fin (n r)).symm
  have hμ : ((fun _ : Fin (n 0) × dyadic_partition_structure (Fin.tail n) => (1 : ℚ) * 1) ∘ (Fin.consEquiv fun r => Fin (n r)).symm) =
      fun _ => 1 := funext fun _ => mul_one 1
  erw [hμ] at h
  have h_sum_bound_8 : ∀ x, ((flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero (Fin (n 0)) (y 0)).mul (val_top_determinant_bound (Fin.tail n) (Fin.tail y))).step_integral x = 0 := fun x => by
    refine (congrArg₂ (· + ·) (sum_eq_zero ?_) (add_zero 0)).trans (add_zero 0)
    rintro (v | v) - <;> rfl
  have h1 := (product_space_is_probability y).mapped_sub h ?_ fun _ => ((product_space_cost_zero y _).trans (h_sum_bound_8 _).symm).le
  have h2 := h.mapped_sub (product_space_is_probability y) ?_ fun _ => ((product_space_cost_zero y _).trans (h_sum_bound_8 _).symm).ge
  · rw [le_antisymm (h1.ex_upper_bound_probabilistic_independence_bounds_2 F hG) (h2.ex_upper_bound_probabilistic_independence_bounds_2 F hG), flat_instance_indexed_norm_entropy_fiber.ex_mul_multiplicative_flat_instance_energy]
  · rintro (u | ⟨r, u⟩) ω ω' hω
    exacts [hω (0, u) rfl, hω (r.succ, u) rfl]
  · rintro ⟨r, u⟩ ω ω' hω
    induction r using Fin.cases with
    | zero => exact hω (.inl u) rfl
    | succ r => exact hω (.inr (r, u)) rfl

theorem product_expectation_closed_form [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → euclidean_plane) {G : ℝ} (hG : 0 < G) :
    (val_top_determinant_bound n y).ex F G = Real.exp ((∑ r, eval_subst_valuation (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [empty_index_expectation_one F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [product_expectation_splits F n y hG, pair_exponential_formula, ih (n := Fin.tail n) (fun r => hn r.succ), Fin.sum_univ_succ, add_div, Real.exp_add,
      Fintype.card_fin]
    rfl
end units

theorem shifted_option_space_expectation (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : euclidean_plane) (p p' : Fin q → euclidean_plane) (c c' : ℝ) {G : ℝ}
    (hG : 0 < G) :
    (shifted_pair s (option_space_construction n p₀' p' c') (option_space_construction n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (eval_subst_valuation ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  let y : Fin q → Fin 4 → euclidean_plane := fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]
  have hp := fiber_selection_satisfies_property s (option_space_is_probability (n := n) p₀' p' c') (option_space_is_probability p₀ p c)
  have hu := (product_space_is_probability (n := n) y).up (c' + c - s * Real.log (Fintype.card (dyadic_partition_structure n)))
  have h_sum_bound_8 : ∀ ω x, (shifted_pair s (option_space_construction n p₀' p' c') (option_space_construction n p₀ p c)).step_integral (fiber_selection_function s (option_space_sample_fn p₀' p' c') (option_space_sample_fn p₀ p c) ω) =
      ((val_top_determinant_bound n y).up (c' + c - s * Real.log (Fintype.card (dyadic_partition_structure n)))).step_integral x := fun ω x => by
    rw [fiber_selection_value, option_space_cost_equals_c, option_space_cost_equals_c]
    exact (((up_adds_constant _ _ x).trans (congrArg (· + _) (product_space_cost_zero y x))).trans (zero_add _)).symm
  have h1 := hp.mapped_sub hu ?_ fun _ => (h_sum_bound_8 _ _).le
  have h2 := hu.mapped_sub hp ?_ fun _ => (h_sum_bound_8 _ _).ge
  · rw [le_antisymm (h1.ex_upper_bound_probabilistic_independence_bounds_2 F hG) (h2.ex_upper_bound_probabilistic_independence_bounds_2 F hG), flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, product_expectation_closed_form F hn y hG, ← Real.exp_add, ← add_div,
      log_card_dependent_fin hn]
    simp only [sub_mul, sum_sub_distrib, mul_sum, y]
    congr 2
    ring
  · rintro ⟨r, u⟩ ω ω' hω
    fin_cases u
    exacts [congrFun (hω (.inr none) rfl) r, hω (.inr (some r)) rfl, congrFun (hω (.inl none) rfl) r,
      hω (.inl (some r)) rfl]
  · rintro ((_ | r) | _ | r) ω ω' hω
    exacts [funext fun r => hω (r, 2) rfl, hω (r, 3) rfl, funext fun r => hω (r, 0) rfl, hω (r, 1) rfl]

theorem convexity_of_expectation {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ) (p₀ : euclidean_plane)
    (p p' : ι → Fin q → euclidean_plane) (c c' : ι → ℝ) (t t' : κ → Fin q → euclidean_plane) (d d' : κ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (onepoint_action s (fun k => option_space_construction n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => option_space_construction n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (onepoint_action s (fun k => option_space_construction n p₀ (t k) (d k)) (fun i => option_space_construction n p₀ (p i) (c i)) m).ex F G ^ (1 - θ) *
        (onepoint_action s (fun k => option_space_construction n p₀ (t' k) (d' k)) (fun i => option_space_construction n p₀ (p' i) (c' i)) m).ex F G ^ θ := by
  let P := onepoint_action s (fun k => option_space_construction n p₀ (t k) (d k)) (fun i => option_space_construction n p₀ (p i) (c i)) m
  let P' := onepoint_action s (fun k => option_space_construction n p₀ (t' k) (d' k)) (fun i => option_space_construction n p₀ (p' i) (c' i)) m
  let one_point_action := onepoint_action s (fun k => option_space_construction n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
    (fun i => option_space_construction n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m
  let y' : P.V → euclidean_plane := P'.y
  let w' : ∀ v, P.X v → ℝ := P'.wt
  have bilinear_sum_eq : ∀ x : euclidean_plane, x = (1 - θ) • x + θ • x := fun x => by module
  have hy : one_point_action.y = (1 - θ) • P.y + θ • y' := by
    funext v
    rcases v with (_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩
    · exact bilinear_sum_eq _
    · exact bilinear_sum_eq _
    · change (1 - θ) • t k r + θ • t' k r + !₂[0, s] = (1 - θ) • (t k r + !₂[0, s]) + θ • (t' k r + !₂[0, s])
      module
    · exact bilinear_sum_eq _
    · exact bilinear_sum_eq _
    · rfl
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ {X : Type} (o : Option X), o.elim (0 : ℝ) (fun _ => 0) =
      (1 - θ) * o.elim (0 : ℝ) (fun _ => 0) + θ * o.elim (0 : ℝ) fun _ => 0 := by
    rintro X (_ | x) <;> simp
  have hw : one_point_action.wt = (1 - θ) • P.wt + θ • w' := by
    funext v x
    rcases v with (_ | ⟨k, l⟩) | _ | ⟨i, l⟩
    exacts [rfl, house_zero_eq_zero_house_function_and_theta_polynomials x, rfl, house_zero_eq_zero_house_function_and_theta_polynomials x]
  have h0 : one_point_action.kronecker_delta_index = (1 - θ) * P.kronecker_delta_index + θ * P.kronecker_delta_index := by
    change P.kronecker_delta_index = _
    ring
  have h := flat_instance_indexed_norm_entropy_fiber.entropy_convexity_inequality F P P.y y' P.wt w' P.kronecker_delta_index P.kronecker_delta_index hθ hG
  rw [← hy, ← hw, ← h0] at h
  exact h

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
