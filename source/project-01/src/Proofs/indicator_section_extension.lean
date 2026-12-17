module

public import Proofs.fiber_supported_function
public import Proofs.tensor_refinement

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations

variable {A B ι κ : Type}

def is_indicator_function (e : weighted_family A) (ψ : A → ∀ l, e.X l) : Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0

theorem indicator_from_conditions {e : weighted_family A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) = 1) (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) :
    is_indicator_function e ψ := fun ω z => by
  split_ifs with h
  · rw [h, h1]
  · exact not_not.1 fun kernel_nonzero => h (h0 ω z kernel_nonzero)

theorem is_indicator_function.one_2 {e : weighted_family A} {ψ : A → ∀ l, e.X l} (h : is_indicator_function e ψ) (ω : A) : e.T ω (ψ ω) = 1 :=
  (h ω _).trans (ite_eq_left rfl)

theorem is_indicator_function.eq {e : weighted_family A} {ψ : A → ∀ l, e.X l} (h : is_indicator_function e ψ) {ω : A} {z} (hz : e.T ω z ≠ 0) : z = ψ ω :=
  not_not.1 fun kernel_nonzero => hz ((h ω z).trans (ite_eq_right kernel_nonzero))

section tell
variable {e : weighted_family A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
  (approximation_step_frobenius_approximation_convergence : ∀ p, A → M p) (q : Q → grid_pair)

def extended_section (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.tensor_preserves M approximation_step_frobenius_approximation_convergence q).X l := Sum.rec (ψ ω) fun p => approximation_step_frobenius_approximation_convergence p ω

theorem is_indicator_function.tensor_preserves (h : is_indicator_function e ψ) : is_indicator_function (e.tensor_preserves M approximation_step_frobenius_approximation_convergence q) (extended_section M approximation_step_frobenius_approximation_convergence q ψ) := by
  refine indicator_from_conditions (fun ω => (ite_eq_left fun _ => rfl).trans (h.one_2 ω)) fun ω z hz => ?_
  have h1 : ∀ p, z (.inr p) = approximation_step_frobenius_approximation_convergence p ω := not_not.1 fun kernel_nonzero => hz (ite_eq_right kernel_nonzero)
  have h2 := h.eq fun h0 => hz ((ite_eq_left h1).trans h0)
  funext l
  rcases l with l | p
  exacts [congrFun h2 l, h1 p]

theorem tensor_projection (ω : A) : (e.tensor_preserves M approximation_step_frobenius_approximation_convergence q).step_integral (extended_section M approximation_step_frobenius_approximation_convergence q ψ ω) = e.step_integral (ψ ω) :=
  congrArg (· + e.kronecker_delta_index) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)
end tell

section main_existence_theorem_homogeneous_approximation_4
variable [Fintype ι] {a : ι → weighted_family A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
def product_section (a : ι → weighted_family A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (weighted_family.main_existence_theorem_homogeneous_approximation_4 a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem lookup_same_index (i : ι) (ω : A) (l : (a i).L) : product_section a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem lookup_different_index_none {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) : product_section a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem lookup_preserves_property (h : ∀ i, is_indicator_function (a i) (ψ i)) : is_indicator_function (weighted_family.main_existence_theorem_homogeneous_approximation_4 a) (product_section a ψ) := by
  classical
  refine indicator_from_conditions (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans ((ite_eq_left fun j l hj => lookup_different_index_none hj ω l).trans ?_)
    refine (sum_eq_single (ψ i ω) (fun x _ kernel_nonzero => ?_) (by simp)).trans
      ((ite_eq_left fun l => lookup_same_index i ω l).trans ((h i).one_2 ω))
    exact ite_eq_right fun hx => kernel_nonzero (funext fun l => Option.some.inj ((hx l).symm.trans (lookup_same_index i ω l)))
  · have h1 : z none = i := not_not.1 fun kernel_nonzero => hz (ite_eq_right kernel_nonzero)
    have coordinate_satisfies_H := fun h0 => hz ((ite_eq_left h1).trans h0)
    have h2 : ∀ j l, j ≠ i → z (some ⟨j, l⟩) = none := not_not.1 fun kernel_nonzero => coordinate_satisfies_H (ite_eq_right kernel_nonzero)
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero fun h0 => coordinate_satisfies_H ((ite_eq_left h2).trans h0)
    have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun kernel_nonzero => hx (ite_eq_right kernel_nonzero)
    obtain rfl := (h i).eq fun h0 => hx ((ite_eq_left h3).trans h0)
    funext l
    rcases l with _ | ⟨j, l⟩
    · exact h1
    · by_cases hj : j = i
      · subst hj
        exact (h3 l).trans (lookup_same_index j ω l).symm
      · exact (h2 j l hj).trans (lookup_different_index_none hj ω l).symm

theorem lookup_value_decomposition (i : ι) (ω : A) : (weighted_family.main_existence_theorem_homogeneous_approximation_4 a).step_integral (product_section a ψ (i, ω)) = (a i).step_integral (ψ i ω) := by
  classical
  refine (add_zero _).trans ((Fintype.sum_option _).trans ((add_comm _ _).trans (congrArg (· + (a i).kronecker_delta_index) ?_)))
  rw [Fintype.sum_sigma, sum_eq_single i (fun j _ hj => sum_eq_zero fun l _ => ?_) (by simp)]
  · exact sum_congr rfl fun l _ => congrArg (fun o : Option _ => o.elim 0 ((a i).wt l)) (lookup_same_index i ω l)
  · exact congrArg (fun o : Option _ => o.elim 0 ((a j).wt l)) (lookup_different_index_none hj ω l)

theorem lookup_injectivity {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : product_section a ψ (i, ω) (some ⟨i, l⟩) = product_section a ψ s' (some ⟨i, l⟩)) : i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  obtain rfl : i = j := not_not.1 fun kernel_nonzero => by
    cases ((lookup_same_index i ω l).symm.trans h).trans (lookup_different_index_none kernel_nonzero ω' l)
  exact ⟨rfl, Option.some.inj (((lookup_same_index i ω l).symm.trans h).trans (lookup_same_index i ω' l))⟩

theorem lookup_transfer_under_equivalence {a' : ι → weighted_family A} {ψ' : ∀ i, A → ∀ l, (a' i).X l} {j : ι} {l : (a j).L} {l' : (a' j).L}
    (hl : ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s' : ι × A}
    (h : product_section a' ψ' s (some ⟨j, l'⟩) = product_section a' ψ' s' (some ⟨j, l'⟩)) :
    product_section a ψ s (some ⟨j, l⟩) = product_section a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi : j = i
  · subst hi
    obtain ⟨rfl, h2⟩ : j = i' ∧ _ := lookup_injectivity h
    exact (lookup_same_index j ω l).trans ((congrArg some (hl _ _ h2)).trans (lookup_same_index j ω' l).symm)
  · have hi' : j ≠ i' := by
      rintro rfl
      exact hi (lookup_injectivity h.symm).1
    exact (lookup_different_index_none hi ω l).trans (lookup_different_index_none hi' ω' l).symm
end main_existence_theorem_homogeneous_approximation_4

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : weighted_family B} {u : weighted_family A} {χ : B → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def sum_selection_function (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) : ∀ v, (growth_estimate s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem sum_selection_satisfies_property (k : B → A → ℚ) (ht : is_indicator_function t χ) (hu : is_indicator_function u ψ) :
    t_is_supported_on_phi_image (growth_estimate s t u k) (fun σ => k σ.1 σ.2) (sum_selection_function s k χ ψ) := fun z => by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  split_ifs with h
  · subst h
    exact (congrArg₂ (k β α * · * ·) (ht.one_2 β) (hu.one_2 α)).trans (by ring)
  · by_contra kernel_nonzero
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 kernel_nonzero
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (ht.eq (right_ne_zero_of_mul h1)) v, congrFun (hu.eq h2) v]

theorem sum_selection_value (k : B → A → ℚ) (σ : B × A) :
    (growth_estimate s t u k).step_integral (sum_selection_function s k χ ψ σ) = t.step_integral (χ σ.1) + u.step_integral (ψ σ.2) :=
  (congrArg (· + (t.kronecker_delta_index + u.kronecker_delta_index)) (Fintype.sum_sum_type _)).trans (add_add_add_comm _ _ _ _)
end link

section pair
variable [Fintype A] (s : ℝ) {t u : weighted_family A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def fiber_selection_function (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (computable_pair_computable_function_closure_5_2 s t u).X v := Sum.rec (χ ω) (ψ ω)

theorem fiber_selection_satisfies_property (ht : is_indicator_function t χ) (hu : is_indicator_function u ψ) : t_is_supported_on_phi_image (computable_pair_computable_function_closure_5_2 s t u) (fun _ => 1) (fiber_selection_function s χ ψ) := by
  classical
  have h := (sum_selection_satisfies_property s (fun β α => if β = α then 1 else 0) ht hu).flatness_restrict (f := fun ω : A => (ω, ω))
    (fun _ _ h => congrArg Prod.fst h) fun σ hσ => ite_eq_right fun h => hσ ⟨σ.1, Prod.ext rfl h⟩
  have hμ : ((fun σ : A × A => if σ.1 = σ.2 then (1 : ℚ) else 0) ∘ fun ω : A => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem fiber_selection_value (ω : A) :
    (computable_pair_computable_function_closure_5_2 s t u).step_integral (fiber_selection_function s χ ψ ω) = t.step_integral (χ ω) + u.step_integral (ψ ω) - s * Real.log (Fintype.card A) :=
  (up_adds_constant _ _ _).trans (congrArg (· + _) (sum_selection_value s _ (ω, ω)))
end pair

section onepoint_action
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → weighted_family A} {a : ι → weighted_family A} (m : Matrix κ ι ℚ)
  {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

def double_sum_selection_function (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (onepoint_action s b a m).X v := Sum.rec (product_section b χ (σ.1.1, σ.2)) (product_section a ψ (σ.1.2, σ.2))

theorem double_sum_selection_satisfies_property (hb : ∀ k, is_indicator_function (b k) (χ k)) (ha : ∀ i, is_indicator_function (a i) (ψ i)) :
    t_is_supported_on_phi_image (onepoint_action s b a m) (fun σ => m σ.1.1 σ.1.2) (double_sum_selection_function s m χ ψ) := by
  classical
  have h := (sum_selection_satisfies_property s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (lookup_preserves_property hb) (lookup_preserves_property ha)).flatness_restrict
    (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ h => by simp only [Prod.ext_iff] at h ⊢; exact ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩)
    fun σ hσ => ite_eq_right fun h => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl h)⟩
  have hμ : ((fun σ : (κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem double_sum_selection_value (σ : (κ × ι) × A) : (onepoint_action s b a m).step_integral (double_sum_selection_function s m χ ψ σ) =
    (b σ.1.1).step_integral (χ _ σ.2) + (a σ.1.2).step_integral (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  rw [← lookup_value_decomposition (ψ := χ), ← lookup_value_decomposition (ψ := ψ)]
  exact (up_adds_constant _ _ _).trans (congrArg (· + _) (sum_selection_value s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))))

theorem double_sum_fiber_property {M : Type} {approximation_step_frobenius_approximation_convergence : A → M} {p : grid_pair}
    (h : ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → approximation_step_frobenius_approximation_convergence ω = approximation_step_frobenius_approximation_convergence ω') :
    well_defined_on_phi_fibers (onepoint_action s b a m) (double_sum_selection_function s m χ ψ) p fun σ => (σ.1.2, approximation_step_frobenius_approximation_convergence σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, almost_every⟩ := h σ.1.2
  obtain ⟨h1, h2⟩ := lookup_injectivity (hσ (.inr (some ⟨σ.1.2, l⟩)) hl)
  exact Prod.ext h1 (almost_every _ _ h2)

theorem fiberwise_constant_implies_equality {M : Type} {approximation_step_frobenius_approximation_convergence : A → M} {p : grid_pair}
    (h : ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → approximation_step_frobenius_approximation_convergence ω = approximation_step_frobenius_approximation_convergence ω') :
    well_defined_on_phi_fibers (onepoint_action s b a m) (double_sum_selection_function s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, approximation_step_frobenius_approximation_convergence σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, almost_every⟩ := h σ.1.1
  obtain ⟨h1, h2⟩ := lookup_injectivity (hσ (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + _) hl))
  exact Prod.ext h1 (almost_every _ _ h2)
end onepoint_action

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
