module

public import Proofs.indicator_section_lift

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
open Flat (eval_subst_valuation)

variable (F : Flat) {q : ℕ}

abbrev dyadic_partition_structure (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem log_card_fintype_eq_sum_log {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (dyadic_partition_structure n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod]
  exact Real.log_prod fun r _ => by exact_mod_cast (hn r).ne'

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

def option_rec_extension (p₀ : euclidean_plane) (p : Fin q → euclidean_plane) (c : ℝ) (ω : dyadic_partition_structure n) : ∀ l, (option_space_construction n p₀ p c).X l :=
  Option.rec ω ω

theorem holds_for_extension (p₀ : euclidean_plane) (p : Fin q → euclidean_plane) (c : ℝ) : is_indicator_function (option_space_construction n p₀ p c) (option_rec_extension p₀ p c) := by
  refine unique_nonvanishing_section (fun ω => by simp [option_space_construction, option_rec_extension]) fun ω z h => ?_
  simp only [option_space_construction] at h
  split_ifs at h with hz
  · funext o
    cases o with
    | none => exact hz.1
    | some i => exact hz.2 i
  · exact absurd rfl h

theorem constant_function_eval (p₀ : euclidean_plane) (p : Fin q → euclidean_plane) (c : ℝ) (x) : (option_space_construction n p₀ p c).step_integral x = c := by
  simp [weighted_family.step_integral, option_space_construction]

private theorem ex_invariant_under_interchange {S : Type} [Fintype S] {μ : S → ℚ} {a b : flat_instance_indexed_norm_entropy_fiber} {φ : S → ∀ v, a.X v}
    {ψ : S → ∀ v, b.X v} (ha : t_is_supported_on_phi_image a μ φ) (hb : t_is_supported_on_phi_image b μ ψ)
    (hab : ∀ v, well_defined_on_phi_fibers b ψ (a.y v) fun s => φ s v) (hba : ∀ v, well_defined_on_phi_fibers a φ (b.y v) fun s => ψ s v)
    (hw : ∀ s, a.step_integral (φ s) = b.step_integral (ψ s)) {G : ℝ} (hG : 0 < G) : a.ex F G = b.ex F G :=
  le_antisymm (by simpa using ha.dominates_ex_le hb hab (c := 0) (fun s => by simp [hw]) F hG)
    (by simpa using hb.dominates_ex_le ha hba (c := 0) (fun s => by simp [hw]) F hG)

private theorem eval_zero_of_vanishing {a : flat_instance_indexed_norm_entropy_fiber} (hw : ∀ v x, a.wt v x = 0) (h0 : a.kronecker_delta_index = 0) (x) : a.step_integral x = 0 := by
  simp [flat_instance_indexed_norm_entropy_fiber.step_integral, hw, h0]

section units
variable {U : Type} [Fintype U] [DecidableEq U]

def of_finite_family (n : Fin q → ℕ) (y : Fin q → U → euclidean_plane) : flat_instance_indexed_norm_entropy_fiber where
  V := Fin q × U
  X v := Fin (n v.1)
  T x := ∑ ω : dyadic_partition_structure n, haveI := Classical.propDecidable (x = fun v : Fin q × U => ω v.1)
    if x = fun v : Fin q × U => ω v.1 then 1 else 0
  y v := y v.1 v.2
  wt _ _ := 0
  kronecker_delta_index := 0

theorem canonical_construction_satisfies_property (y : Fin q → U → euclidean_plane) :
    t_is_supported_on_phi_image (of_finite_family n y) (fun _ : dyadic_partition_structure n => 1) fun ω (v : Fin q × U) => ω v.1 :=
  fun _ => rfl

theorem canonical_construction_eval_zero (y : Fin q → U → euclidean_plane) (x) : (of_finite_family n y).step_integral x = 0 := by
  simp [flat_instance_indexed_norm_entropy_fiber.step_integral, of_finite_family]

theorem ex_formula_single_type [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → euclidean_plane) (G : ℝ) :
    (flat_instance_indexed_norm_entropy_fiber.stdBasis_x M y).ex F G = Real.exp (eval_subst_valuation y * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have hT : (flat_instance_indexed_norm_entropy_fiber.stdBasis_x M y).T ≠ 0 := fun h => by
    have := congrFun h fun _ => m
    simp [flat_instance_indexed_norm_entropy_fiber.stdBasis_x] at this
    exact one_ne_zero this
  rw [flat_instance_indexed_norm_entropy_fiber.ex_eq_exp_when_nonzero F G hT, flat_instance_indexed_norm_entropy_fiber.constant_map_entropy_formula]

theorem ex_empty_product (n : Fin 0 → ℕ) (y : Fin 0 → U → euclidean_plane) {G : ℝ} (hG : 0 < G) :
    (of_finite_family n y).ex F G = 1 := by
  have hb := (satisfies_property_symmetrized_configurations Unit fun _ : Unit => (0 : euclidean_plane)).equiv_reindex (Equiv.ofUnique (dyadic_partition_structure n) Unit)
  rw [ex_invariant_under_interchange F (canonical_construction_satisfies_property y) hb (fun _ s s' _ => by rw [Subsingleton.elim s s'])
    (fun _ s s' _ => by rw [Subsingleton.elim s s'])
    (fun _ => (eval_zero_of_vanishing (fun _ _ => rfl) rfl _).trans (eval_zero_of_vanishing (fun _ _ => rfl) rfl _).symm) hG,
    ex_formula_single_type]
  simp

theorem ex_recursive_step [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → euclidean_plane) {G : ℝ}
    (hG : 0 < G) : (of_finite_family n y).ex F G =
      (flat_instance_indexed_norm_entropy_fiber.stdBasis_x (Fin (n 0)) (y 0)).ex F G * (of_finite_family (Fin.tail n) (Fin.tail y)).ex F G := by
  have hb := (satisfies_property_symmetrized_configurations (Fin (n 0)) (y 0)).mul (canonical_construction_satisfies_property (n := Fin.tail n) (Fin.tail y))
  simp only [mul_one] at hb
  have ha := (canonical_construction_satisfies_property (n := n) y).equiv_reindex (Fin.consEquiv fun r => Fin (n r))
  rw [← flat_instance_indexed_norm_entropy_fiber.mul_ex_multiplicative, ex_invariant_under_interchange F ha hb ?_ ?_ (fun _ => (eval_zero_of_vanishing (fun _ _ => rfl) rfl _).trans
    (eval_zero_of_vanishing (by rintro (v | v) x <;> rfl) (by simp [flat_instance_indexed_norm_entropy_fiber.mul, flat_instance_indexed_norm_entropy_fiber.stdBasis_x, of_finite_family]) _).symm) hG]
  · rintro ⟨r, u⟩
    cases r using Fin.cases with
    | zero => exact fun s s' hs => hs (.inl u) rfl
    | succ r => exact fun s s' hs => hs (.inr (r, u)) rfl
  · rintro (u | ⟨r, u⟩) s s' hs
    · exact hs (0, u) rfl
    · exact hs (r.succ, u) rfl

theorem ex_closed_form [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → euclidean_plane) {G : ℝ} (hG : 0 < G) :
    (of_finite_family n y).ex F G = Real.exp ((∑ r, eval_subst_valuation (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [ex_empty_product F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [ex_recursive_step F n y hG, ex_formula_single_type, ih (n := Fin.tail n) (fun r => hn r.succ),
      Fin.sum_univ_succ, add_div, Real.exp_add, Fintype.card_fin]
    rfl
end units

theorem ex_shifted_pair_formula (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : euclidean_plane) (p p' : Fin q → euclidean_plane) (c c' : ℝ)
    {G : ℝ} (hG : 0 < G) :
    (shifted_pair s (option_space_construction n p₀' p' c') (option_space_construction n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (eval_subst_valuation ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  have ha := fiber_coproduct_section_predicate s (holds_for_extension (n := n) p₀' p' c') (holds_for_extension p₀ p c)
  have hb := (canonical_construction_satisfies_property (n := n) fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]).up
    (c' + c - s * Real.log (Fintype.card (dyadic_partition_structure n)))
  rw [ex_invariant_under_interchange F ha hb ?_ ?_ ?_ hG, flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift, ex_closed_form F hn _ hG, log_card_fintype_eq_sum_log hn,
    ← Real.exp_add, ← add_div]
  · congr 2
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  · rintro ((_ | r) | (_ | r)) ω ω' hs
    · exact funext fun r => hs (r, 2) rfl
    · exact hs (r, 3) rfl
    · exact funext fun r => hs (r, 0) rfl
    · exact hs (r, 1) rfl
  · rintro ⟨r, j⟩ ω ω' hs
    fin_cases j
    · exact congrFun (hs (.inr none) rfl) r
    · exact hs (.inr (some r)) rfl
    · exact congrFun (hs (.inl none) rfl) r
    · exact hs (.inl (some r)) rfl
  · intro ω
    rw [fiber_coproduct_section_eval, constant_function_eval, constant_function_eval]
    simp [flat_instance_indexed_norm_entropy_fiber.step_integral, flat_instance_indexed_norm_entropy_fiber.up, of_finite_family]

theorem ex_convexity_bound {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ)
    (p₀ : euclidean_plane) (p p' : ι → Fin q → euclidean_plane) (c c' : ι → ℝ) (t t' : κ → Fin q → euclidean_plane) (d d' : κ → ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (onepoint_action s (fun k => option_space_construction n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => option_space_construction n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (onepoint_action s (fun k => option_space_construction n p₀ (t k) (d k)) (fun i => option_space_construction n p₀ (p i) (c i)) m).ex F G
          ^ (1 - θ) *
        (onepoint_action s (fun k => option_space_construction n p₀ (t' k) (d' k)) (fun i => option_space_construction n p₀ (p' i) (c' i)) m).ex F G
          ^ θ := by
  let P := onepoint_action s (fun k => option_space_construction n p₀ (t k) (d k)) (fun i => option_space_construction n p₀ (p i) (c i)) m
  let P' := onepoint_action s (fun k => option_space_construction n p₀ (t' k) (d' k)) (fun i => option_space_construction n p₀ (p' i) (c' i)) m
  convert flat_instance_indexed_norm_entropy_fiber.ex_convex_inequality F P P.y P'.y P.wt P'.wt P.kronecker_delta_index P'.kronecker_delta_index hθ hG using 3
  · simp only [P, P', onepoint_action, link_exists_lift, flat_instance_indexed_norm_entropy_fiber.up, flat_instance_indexed_norm_entropy_fiber.update_fields]
    congr 1
    · funext v
      erw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, weighted_family.block_diagonal_matrix_house_bound_infrastructure, option_space_construction, Option.elim_none, Option.elim_some,
          Pi.add_apply, Pi.smul_apply] <;> module
    · funext v x
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;> first
        | rfl | cases x <;> exact (by ring : (0 : ℝ) = (1 - θ) * 0 + θ * 0)
    · simp [weighted_family.block_diagonal_matrix_house_bound_infrastructure]
      ring
  · rfl
  · rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
