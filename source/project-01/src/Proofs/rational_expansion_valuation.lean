module

public import Proofs.shift_invariant_functional

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_family
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)] [∀ ω, Fintype (P' ω)]

def has_rational_expansion (e : weighted_family A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, chi_extended (x = n ω p) * c ω p

theorem has_rational_expansion.self (e : weighted_family A) : e.has_rational_expansion (fun _ y => y) e.T := fun ω x => (sum_indicator_eq_at_symm_indexed_norm_entropy_fiber x (e.T ω)).symm

def merge_two_families (e : weighted_family A) (f : weighted_family B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l := Sum.rec x y

theorem mul_expansion_val_sum (e : weighted_family A) (f : weighted_family B) (x y) : (e.mul f).step_integral (merge_two_families e f x y) = e.step_integral x + f.step_integral y := mul_expectation ..

theorem has_rational_expansion.mul {e : weighted_family A} {f : weighted_family B} {n c n' c'} (h : e.has_rational_expansion (P := P) n c) (h' : f.has_rational_expansion (P := P') n' c') :
    (e.mul f).has_rational_expansion (P := fun ω => P ω.1 × P' ω.2) (fun ω p => merge_two_families e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h _ _) (h' _ _)).trans ((sum_mul_sum ..).trans ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)
  refine (prop_indicator_and_mul _ _).symm.trans (congrArg chi_extended (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | l)
    exacts [congrFun H.1 l, congrFun H.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem has_rational_expansion.main_existence_theorem_homogeneous_approximation_4 [Fintype ι] {a : ι → weighted_family A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).has_rational_expansion (P := P i) (n i) (c i)) :
    (main_existence_theorem_homogeneous_approximation_4 a).has_rational_expansion (P := fun ω => P ω.1 ω.2) (fun ω p => pair_shift a ω.1 (n ω.1 ω.2 p)) fun ω => c ω.1 ω.2 := fun ω x => by
  simp only [pi_T_expand_sigma, h ω.1 ω.2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_left_comm (chi_extended (x = pair_shift a ω.1 _)), sum_indicator_eq_at_indexed_norm_entropy_fiber]

theorem has_rational_expansion.implies_loc {e e' : weighted_family A} {m n c} (h : e.has_rational_expansion (P := P) m c) (h' : e'.has_rational_expansion n c)
    (det_bound_divisibility : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') → m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.step_integral (m ω p) ≤ e'.step_integral (n ω p)) : e.Loc e' := by
  let R (l : e.L) (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) : Prop :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have hR (x ω p) : (∀ l, R l x (n ω p)) ↔ x = m ω p :=
    ⟨fun H => funext fun l => let ⟨ω', p', h₁, h₂⟩ := H l; h₂.trans (det_bound_divisibility l ω p ω' p' h₁).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  refine Loc.matrix_property_by_entrywise_induction n c h' (conjunctive_kernel_mem e.d R (fun l x₁ x₂ x₁' x₂' h₁ h₂ => propext ?_) fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hR, h ω x]) fun ω x p _ hx => ?_
  · refine exists₂_congr fun ω p => and_congr (forall₂_congr fun l' hl' => ?_) ?_
    · rw [h₂ l' hl']
    · rw [h₁ l rfl]
  · obtain rfl := (hR _ _ _).1 (prop_indicator_ne_zero_iff.1 hx)
    exact hw ω p

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_family
