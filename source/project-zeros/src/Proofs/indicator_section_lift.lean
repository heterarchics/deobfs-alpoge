module

public import Proofs.fiber_supported_function
public import Proofs.fiber_extension_refinement

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations

variable {A B ι κ : Type}

def is_indicator_function (e : weighted_family A) (ψ : A → ∀ l, e.X l) : Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0

theorem unique_nonvanishing_section {e : weighted_family A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) = 1)
    (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) : is_indicator_function e ψ := by
  intro ω z
  split_ifs with hz
  · exact hz ▸ h1 ω
  · exact not_not.1 fun h => hz (h0 ω z h)

theorem is_indicator_function.stab_one {e : weighted_family A} {ψ : A → ∀ l, e.X l} (h : is_indicator_function e ψ) (ω : A) : e.T ω (ψ ω) = 1 := by
  rw [h, ite_eq_left rfl]

theorem is_indicator_function.eq {e : weighted_family A} {ψ : A → ∀ l, e.X l} (h : is_indicator_function e ψ) {ω : A} {z} (hz : e.T ω z ≠ 0) :
    z = ψ ω :=
  not_not.1 fun kernel_nonzero_2 => hz (by rw [h, ite_eq_right kernel_nonzero_2])

section tell
variable {e : weighted_family A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type)
  [∀ p, Fintype (M p)] (approximation_step_frobenius_approximation_convergence : ∀ p, A → M p) (q : Q → euclidean_plane)

def lift_sum_sections (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.pi_map_x M approximation_step_frobenius_approximation_convergence q).X l :=
  Sum.rec (ψ ω) fun p => approximation_step_frobenius_approximation_convergence p ω

theorem is_indicator_function.pi_map_x (h : is_indicator_function e ψ) : is_indicator_function (e.pi_map_x M approximation_step_frobenius_approximation_convergence q) (lift_sum_sections M approximation_step_frobenius_approximation_convergence q ψ) := by
  refine unique_nonvanishing_section (fun ω => (ite_eq_left fun _ => rfl).trans (h.stab_one ω)) fun ω z hz => ?_
  by_cases hp : ∀ p, z (.inr p) = approximation_step_frobenius_approximation_convergence p ω
  · have e1 := h.eq ((ite_eq_left hp).symm.trans_ne hz)
    funext v
    cases v with
    | inl l => exact congrFun e1 l
    | inr p => exact hp p
  · exact absurd (ite_eq_right hp) hz

theorem lift_sum_eval (ω : A) : (e.pi_map_x M approximation_step_frobenius_approximation_convergence q).step_integral (lift_sum_sections M approximation_step_frobenius_approximation_convergence q ψ ω) = e.step_integral (ψ ω) := by
  simp only [weighted_family.step_integral]
  erw [Fintype.sum_sum_type]
  simp [weighted_family.pi_map_x, lift_sum_sections]
end tell

section block_diagonal_matrix_house_bound_infrastructure
variable [Fintype ι] {a : ι → weighted_family A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
def product_section (a : ι → weighted_family A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (weighted_family.block_diagonal_matrix_house_bound_infrastructure a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem pi_section_diag (i : ι) (ω : A) (l : (a i).L) :
    product_section a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem pi_section_off_diag {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) :
    product_section a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem pi_lift_preserves_predicate (h : ∀ i, is_indicator_function (a i) (ψ i)) : is_indicator_function (weighted_family.block_diagonal_matrix_house_bound_infrastructure a) (product_section a ψ) := by
  refine unique_nonvanishing_section (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans <| (ite_eq_left fun j l hj => pi_section_off_diag hj ω l).trans <|
      (sum_eq_single (ψ i ω) ?_ (by simp)).trans <|
      (ite_eq_left fun l => pi_section_diag i ω l).trans ((h i).stab_one ω)
    refine fun x _ hx => ite_eq_right fun hl => hx (funext fun l => ?_)
    exact (Option.some.inj ((pi_section_diag i ω l).symm.trans (hl l))).symm
  · simp only [weighted_family.block_diagonal_matrix_house_bound_infrastructure, flat_instance_indexed_norm_entropy_fiber.marginalize_to_index] at hz
    split_ifs at hz with h1 h2
    · obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hz
      have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun h3 => hx (ite_eq_right h3)
      obtain rfl := (h i).eq ((ite_eq_left h3).symm.trans_ne hx)
      funext o
      rcases o with _ | ⟨j, l⟩
      · exact h1
      · by_cases hj : j = i
        · subst hj
          rw [h3 l, pi_section_diag]
        · rw [h2 j l hj, pi_section_off_diag hj]
    all_goals exact absurd rfl hz

theorem pi_lift_eval_component (i : ι) (ω : A) : (weighted_family.block_diagonal_matrix_house_bound_infrastructure a).step_integral (product_section a ψ (i, ω)) = (a i).step_integral (ψ i ω) := by
  simp only [weighted_family.step_integral]
  erw [Fintype.sum_option, Fintype.sum_sigma, sum_eq_single i]
  · simp [weighted_family.block_diagonal_matrix_house_bound_infrastructure, product_section, add_comm]
  · exact fun j _ hj => sum_eq_zero fun y _ =>
      congrArg (fun o => Option.elim o 0 ((a j).wt y)) (pi_section_off_diag hj ω y)
  · exact fun h => absurd (mem_univ i) h

theorem pi_section_diag_injective {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : product_section a ψ (i, ω) (some ⟨i, l⟩) = product_section a ψ s' (some ⟨i, l⟩)) :
    i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  rw [pi_section_diag] at h
  by_cases hi : i = j
  · subst hi
    rw [pi_section_diag] at h
    exact ⟨rfl, Option.some.inj h⟩
  · rw [pi_section_off_diag hi] at h
    cases h

theorem pi_section_transfer {a' : ι → weighted_family A} {ψ' : ∀ i, A → ∀ l, (a' i).X l} {j : ι} {l : (a j).L}
    {l' : (a' j).L} (hl : ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s' : ι × A}
    (h : product_section a' ψ' s (some ⟨j, l'⟩) = product_section a' ψ' s' (some ⟨j, l'⟩)) :
    product_section a ψ s (some ⟨j, l⟩) = product_section a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi : j = i
  · subst hi
    obtain ⟨h1, h2⟩ := pi_section_diag_injective h
    dsimp only at h1 h2
    subst h1
    rw [pi_section_diag, pi_section_diag, hl _ _ h2]
  · have hi' : j ≠ i' := by
      rintro rfl
      rw [pi_section_off_diag hi, pi_section_diag] at h
      cases h
    rw [pi_section_off_diag hi, pi_section_off_diag hi']
end block_diagonal_matrix_house_bound_infrastructure

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : weighted_family B} {u : weighted_family A} {χ : B → ∀ l, t.X l}
  {ψ : A → ∀ l, u.X l}

def bifunctor_section (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) :
    ∀ v, (link_exists_lift s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem bifunctor_section_predicate (k : B → A → ℚ) (ht : is_indicator_function t χ) (hu : is_indicator_function u ψ) :
    t_is_supported_on_phi_image (link_exists_lift s t u k) (fun σ => k σ.1 σ.2) (bifunctor_section s k χ ψ) := by
  intro z
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  have e : z = bifunctor_section s k χ ψ (β, α) ↔
      (fun l => z (.inl l) : ∀ l, t.X l) = χ β ∧ (fun l => z (.inr l) : ∀ l, u.X l) = ψ α := by
    refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => funext fun v => ?_⟩
    cases v with
    | inl l => exact congrFun h1 l
    | inr l => exact congrFun h2 l
  refine (congrArg₂ (fun x y => k β α * x * y) (ht β _) (hu α _)).trans ?_
  by_cases h1 : (fun l => z (.inl l) : ∀ l, t.X l) = χ β
  · by_cases h2 : (fun l => z (.inr l) : ∀ l, u.X l) = ψ α
    · rw [ite_eq_left (e.2 ⟨h1, h2⟩)]
      exact (congrArg₂ (fun x y => k β α * x * y) (ite_eq_left h1) (ite_eq_left h2)).trans (by simp)
    · rw [ite_eq_right fun h => h2 (e.1 h).2]
      exact (congrArg (k β α * _ * ·) (ite_eq_right h2)).trans (mul_zero _)
  · rw [ite_eq_right fun h => h1 (e.1 h).1]
    exact (congrArg (fun x => k β α * x * _) (ite_eq_right h1)).trans (by simp)

theorem bifunctor_section_eval (k : B → A → ℚ) (σ : B × A) :
    (link_exists_lift s t u k).step_integral (bifunctor_section s k χ ψ σ) = t.step_integral (χ σ.1) + u.step_integral (ψ σ.2) := by
  simp only [flat_instance_indexed_norm_entropy_fiber.step_integral, weighted_family.step_integral]
  erw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _
end link

section pair
variable [Fintype A] (s : ℝ) {t u : weighted_family A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def fiber_coproduct_section (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (shifted_pair s t u).X v :=
  Sum.rec (χ ω) (ψ ω)

open Classical in
theorem fiber_coproduct_section_predicate (ht : is_indicator_function t χ) (hu : is_indicator_function u ψ) :
    t_is_supported_on_phi_image (shifted_pair s t u) (fun _ => 1) (fiber_coproduct_section s χ ψ) := by
  refine t_is_supported_on_phi_image.up ?_ _
  have h := (bifunctor_section_predicate s (fun β α => if β = α then 1 else 0) ht hu).injective_reindex
    (f := fun ω : A => (ω, ω)) (fun _ _ e => congrArg Prod.fst e)
    fun σ hσ => ite_eq_right fun e => hσ ⟨σ.1, Prod.ext rfl e⟩
  have e : (fun σ : A × A => if σ.1 = σ.2 then (1 : ℚ) else 0) ∘ (fun ω => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  exact e ▸ h

theorem fiber_coproduct_section_eval (ω : A) :
    (shifted_pair s t u).step_integral (fiber_coproduct_section s χ ψ ω) =
      t.step_integral (χ ω) + u.step_integral (ψ ω) - s * Real.log (Fintype.card A) := by
  refine (valuation_of_shifted_locus _ _ _).trans ?_
  rw [sub_eq_add_neg]
  exact congrArg (· + _) (bifunctor_section_eval s _ (ω, ω))
end pair

section onepoint_action
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → weighted_family A} {a : ι → weighted_family A}
  (m : Matrix κ ι ℚ) {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

def double_sum_selection_function (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (onepoint_action s b a m).X v := Sum.rec (product_section b χ (σ.1.1, σ.2)) (product_section a ψ (σ.1.2, σ.2))

open Classical in
theorem product_construction_satisfies_property (hb : ∀ k, is_indicator_function (b k) (χ k)) (ha : ∀ i, is_indicator_function (a i) (ψ i)) :
    t_is_supported_on_phi_image (onepoint_action s b a m) (fun σ => m σ.1.1 σ.1.2) (double_sum_selection_function s m χ ψ) := by
  refine t_is_supported_on_phi_image.up ?_ _
  have h := (bifunctor_section_predicate s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (pi_lift_preserves_predicate hb)
    (pi_lift_preserves_predicate ha)).injective_reindex (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ e => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e))
      (congrArg (·.1.2) e))
    fun σ hσ => ite_eq_right fun e => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl e)⟩
  have e : (fun σ : (κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      (fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  exact e ▸ h

theorem product_construction_valuation_formula (σ : (κ × ι) × A) : (onepoint_action s b a m).step_integral (double_sum_selection_function s m χ ψ σ) =
    (b σ.1.1).step_integral (χ _ σ.2) + (a σ.1.2).step_integral (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  refine (valuation_of_shifted_locus _ _ _).trans ?_
  rw [sub_eq_add_neg]
  refine congrArg (· + _) ((bifunctor_section_eval s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))).trans ?_)
  rw [pi_lift_eval_component, pi_lift_eval_component]

theorem product_construction_first_projection_separates {M : Type} {approximation_step_frobenius_approximation_convergence : A → M} {p : euclidean_plane}
    (h : ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → approximation_step_frobenius_approximation_convergence ω = approximation_step_frobenius_approximation_convergence ω') :
    well_defined_on_phi_fibers (onepoint_action s b a m) (double_sum_selection_function s m χ ψ) p fun σ => (σ.1.2, approximation_step_frobenius_approximation_convergence σ.2) := by
  intro σ σ' H
  obtain ⟨l, hp, hl⟩ := h σ.1.2
  obtain ⟨e1, e2⟩ := pi_section_diag_injective (a := a) (ψ := ψ) (ω := σ.2) (s' := (σ'.1.2, σ'.2)) (l := l)
    (H (.inr (some ⟨σ.1.2, l⟩)) hp)
  exact Prod.ext e1 (hl _ _ e2)

theorem product_construction_second_projection_separates {M : Type} {approximation_step_frobenius_approximation_convergence : A → M} {p : euclidean_plane}
    (h : ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → approximation_step_frobenius_approximation_convergence ω = approximation_step_frobenius_approximation_convergence ω') :
    well_defined_on_phi_fibers (onepoint_action s b a m) (double_sum_selection_function s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, approximation_step_frobenius_approximation_convergence σ.2) := by
  intro σ σ' H
  obtain ⟨l, hp, hl⟩ := h σ.1.1
  obtain ⟨e1, e2⟩ := pi_section_diag_injective (a := b) (ψ := χ) (ω := σ.2) (s' := (σ'.1.1, σ'.2)) (l := l)
    (H (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + !₂[0, s]) hp))
  exact Prod.ext e1 (hl _ _ e2)
end onepoint_action

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
