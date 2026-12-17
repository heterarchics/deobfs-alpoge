module

public import Proofs.indexed_norm_entropy_shift

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_family
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)]
  [∀ ω, Fintype (P' ω)]

def has_rational_expansion (e : weighted_family A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, Z_F_family (x = n ω p) * c ω p

theorem has_rational_expansion.self (e : weighted_family A) : e.has_rational_expansion (fun _ y => y) e.T :=
  fun ω x => (sum_indicator_singleton_left x (e.T ω)).symm

def min_add_x (e : weighted_family A) (f : weighted_family B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l :=
  Sum.rec x y

theorem extactic_mul_additive (e : weighted_family A) (f : weighted_family B) (x y) :
    (e.mul f).step_integral (min_add_x e f x y) = e.step_integral x + f.step_integral y :=
  mul_eval_add e f _

theorem has_rational_expansion.mul {e : weighted_family A} {f : weighted_family B} {n c n' c'} (h : e.has_rational_expansion (P := P) n c)
    (h' : f.has_rational_expansion (P := P') n' c') :
    (e.mul f).has_rational_expansion (P := fun ω => P ω.1 × P' ω.2)
      (fun ω p => min_add_x e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h ω.1 _) (h' ω.2 _)).trans ?_
  beta_reduce
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_mul_mul_comm, ← indicator_conjunction_multiplicative]
  exact congrArg (· * _) (congrArg Z_F_family (propext ⟨fun H => funext (Sum.rec (congrFun H.1)
    (congrFun H.2)), fun H => H ▸ ⟨rfl, rfl⟩⟩))

theorem has_rational_expansion.block_diagonal_matrix_house_bound_infrastructure [Fintype ι] {a : ι → weighted_family A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).has_rational_expansion (P := P i) (n i) (c i)) :
    (block_diagonal_matrix_house_bound_infrastructure a).has_rational_expansion (P := fun ω => P ω.1 ω.2) (fun ω p => pair_shift a ω.1 (n ω.1 ω.2 p))
      fun ω => c ω.1 ω.2 := fun ω z =>
  (fiber_sum_decomposition_tensor_product_filtration a ω z).trans <| by
    simp_rw [h ω.1 ω.2, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ =>
      (sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (sum_indicator_singleton_right _ _)

theorem has_rational_expansion.depends_on {e e' : weighted_family A} {m n c} (h : e.has_rational_expansion (P := P) m c) (h' : e'.has_rational_expansion n c)
    (det_bound_divisibility : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') →
      m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.step_integral (m ω p) ≤ e'.step_integral (n ω p)) : e.Loc e' := by
  let R l (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have key : ∀ x ω p, (∀ l, R l x (n ω p)) ↔ x = m ω p := fun x ω p =>
    ⟨fun H => funext fun l => let ⟨ω', p', hn, hx⟩ := H l; hx.trans (det_bound_divisibility l ω p ω' p' hn).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  have hR : ∀ l, kernel_well_defined_on_fibers_weight_system_pairing e.d e'.d (e.d l) (R l) := fun l _ _ _ _ hx hx' => by
    simp +contextual only [R, hx l rfl, hx']
  exact Loc.loc_criterion_via_finite_decomposition n c h' (kernel_contains_indicator_of_intersection e.d R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [h ω x, key])
    fun ω x p _ hK => (key x ω p).1 (indicator_nonzero_iff.1 hK) ▸ hw ω p

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_family
