module
public import Proofs.zmod_cast_powers

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace modular_reduction_counting_independence.zmod_crt_matrix_action

theorem zmod_crt_injectivity_zmod_crt_matrix_action {m k N : ℕ} [NeZero m] [NeZero k] (hN : N = m * k) {a a' : ZMod m} {h h' : ZMod k}
    (e : ((a.val + m * h.val : ℕ) : ZMod N) = ((a'.val + m * h'.val : ℕ) : ZMod N)) : a = a' ∧ h = h' := by
  have hlt : ∀ (b : ZMod m) (g : ZMod k), b.val + m * g.val < N := by
    intro b g
    have hb := ZMod.val_lt b
    have hg := ZMod.val_lt g
    rw [hN]
    calc b.val + m * g.val < m + m * g.val := by omega
      _ = m * (g.val + 1) := by ring
      _ ≤ m * k := Nat.mul_le_mul_left _ hg
  have e' := congrArg ZMod.val e
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a h), Nat.mod_eq_of_lt (hlt a' h')] at e'
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h1 : a.val = a'.val := by
    have := congrArg (· % m) e'
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt a')]
      using this
  rw [h1] at e'
  have h2 : h.val = h'.val := Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e')
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

def zmod_pair_to_top (E : main_structure_spectral_character_approximation L) (ι : Type) (r : ℕ) :
    (ι → vec_mod_q E.w.D (E.P ^ r)) × (ι → vec_mod_q E.w.D (E.complement_power r)) → (ι → vec_mod_q E.w.D E.top) :=
  fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)

theorem combine_pair_bijective (E : main_structure_spectral_character_approximation L) (ι : Type) [Fintype ι] [DecidableEq ι] {r : ℕ}
    (hr : r ≤ ⌈E.Z ^ 5⌉₊) : Function.Bijective (zmod_pair_to_top E ι r) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p p' e => ?_, ?_⟩
  · have hij : ∀ i j, p.1 i j = p'.1 i j ∧ p.2 i j = p'.2 i j := fun i j =>
      zmod_crt_injectivity_zmod_crt_matrix_action (top_factors_as_P_pow_r_times_quotient E hr) (congrFun (congrFun e i) j)
    exact Prod.ext (funext fun i => funext fun j => (hij i j).1) (funext fun i => funext fun j => (hij i j).2)
  · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [top_factors_as_P_pow_r_times_quotient E hr, mul_pow, mul_pow]

def matrix_group_hom_action (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {bounded_rat_expr : ι → ℕ}
    (hD : ∀ i, E.P ^ r ∣ bounded_rat_expr i) : (∀ i, vec_mod_q E.w.D (bounded_rat_expr i)) →+ (ι → vec_mod_q E.w.D (E.P ^ r)) where
  toFun d i j := ∑ l, G i l • ZMod.castHom (hD l) (ZMod (E.P ^ r)) (d l j)
  map_zero' := by
    funext i j
    simp
  map_add' d d' := by
    funext i j
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

theorem matrix_hom_eval_eq (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {bounded_rat_expr : ι → ℕ}
    [∀ i, NeZero (bounded_rat_expr i)] (hD : ∀ i, E.P ^ r ∣ bounded_rat_expr i) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i)) (i : ι) (o : product_finite_type) :
    E.matrix_transformed_family G r D i o = matrix_group_hom_action E G r hD (fun l => D l o) i := by
  funext j
  simp only [main_structure_spectral_character_approximation.matrix_transformed_family, matrix_group_hom_action, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    elliptic_crt_lift.is_zmod_reduction, zmod_val_cast_divisor (hD _)]

theorem matrix_hom_surjective_det_one (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {bounded_rat_expr : ι → ℕ} [∀ i, NeZero (bounded_rat_expr i)] (hD : ∀ i, E.P ^ r ∣ bounded_rat_expr i) (hG : G.det = 1) :
    Function.Surjective (matrix_group_hom_action E G r hD) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  intro a
  refine ⟨fun l j => (((∑ m, G.adjugate l m • a m j).val : ℕ) : ZMod (bounded_rat_expr l)), ?_⟩
  funext i j
  simp only [matrix_group_hom_action, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_natCast, ZMod.natCast_zmod_val, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have hm : ∀ m, ∑ l, G i l * G.adjugate l m = (G * G.adjugate) i m := fun m => (Matrix.mul_apply).symm
  simp only [hm, Matrix.mul_adjugate, hG, one_smul, Matrix.one_apply, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

def zmod_shift_equiv_zmod_crt_matrix_action {ι D Y : Type} {le_self_pow_one bounded_rat_expr : ι → ℕ} :
    (∀ i, D → ZMod (le_self_pow_one i)) × ((∀ i, D → ZMod (bounded_rat_expr i)) × Y) ≃ (∀ i, D → ZMod (le_self_pow_one i)) × ((∀ i, D → ZMod (bounded_rat_expr i)) × Y)
    where
  toFun p := (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (le_self_pow_one i)), p.2)
  invFun p := (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (le_self_pow_one i)), p.2)
  left_inv p := by simp
  right_inv p := by simp

def add_action_equiv {A B : Type} [AddCommGroup B] (f : A → B) : A × B ≃ A × B where
  toFun p := (p.1, p.2 + f p.1)
  invFun p := (p.1, p.2 - f p.1)
  left_inv p := by simp
  right_inv p := by simp

end modular_reduction_counting_independence.zmod_crt_matrix_action

end spectral_character_approximation.main_structure_spectral_character_approximation

end
