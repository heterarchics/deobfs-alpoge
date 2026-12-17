module

public import Proofs.diophantine_approximation_stability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.elliptic_crt_lift
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def crt_lift_add {D μ : Type} (q : Option μ → ℕ) (v : ∀ i, vec_mod_q D (q i)) : ∀ i, vec_mod_q D (q i)
  | none => v none
  | some k => v (some k) + fun j => (((v none j).val : ℕ) : ZMod (q (some k)))

def crt_lift_sub {D μ : Type} (q : Option μ → ℕ) (v : ∀ i, vec_mod_q D (q i)) : ∀ i, vec_mod_q D (q i)
  | none => v none
  | some k => v (some k) - fun j => (((v none j).val : ℕ) : ZMod (q (some k)))

def decode_equiv (D : Type) {μ : Type} (q : Option μ → ℕ) : (∀ i, vec_mod_q D (q i)) ≃ (∀ i, vec_mod_q D (q i)) where
  toFun := crt_lift_add q
  invFun := crt_lift_sub q
  left_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => simp [crt_lift_add, crt_lift_sub]
  right_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => simp [crt_lift_add, crt_lift_sub]

def elliptic_crt_lift_2 (E : main_structure_spectral_character_approximation L) {μ : Type} {q : Option μ → ℕ} (V : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) :
    ∀ i, product_finite_type → vec_mod_q E.w.D (q i)
  | none => V none
  | some k => E.add_mod_q (V (some k)) (V none)

theorem elliptic_crt_lift_preserves_condition (E : main_structure_spectral_character_approximation L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    [∀ i, NeZero (q i)] {V : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)} (hV : E.family_independence V) : E.family_independence (elliptic_crt_lift_2 E V) := by
  have h := independent_family_measure.indep_equiv_map hV (decode_equiv E.w.D q)
  have he : (fun o i => elliptic_crt_lift_2 E V i o) = fun o => decode_equiv E.w.D q (fun i => V i o) := by
    funext o i
    cases i with
    | none => rfl
    | some k => rfl
  unfold main_structure_spectral_character_approximation.family_independence
  rw [he]
  exact h

theorem is_zmod_reduction (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type) (j : E.w.D) :
    E.lift_to_power r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [main_structure_spectral_character_approximation.lift_to_power, basis_repr_to_zmod, field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map]
  rw [additive_combinatorics_sieve.Field.lift_vec_to_O, Module.Basis.repr_sum_self, Int.cast_natCast]

theorem elliptic_crt_lift_additivity_mod (E : main_structure_spectral_character_approximation L) {μ : Type} {q : Option μ → ℕ} [∀ i, NeZero (q i)]
    (V : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (r : ℕ) (k : μ) (hq : E.P ^ r ∣ q (some k)) (o : product_finite_type) :
    E.lift_to_power r (elliptic_crt_lift_2 E V (some k)) o = E.lift_to_power r (V (some k)) o + E.lift_to_power r (V none) o := by
  funext j
  simp only [is_zmod_reduction, Pi.add_apply]
  have hc : ∀ a : ZMod (q (some k)), ((a.val : ℕ) : ZMod (E.P ^ r)) = ZMod.castHom hq (ZMod (E.P ^ r)) a := by
    intro a
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hc, hc, show elliptic_crt_lift_2 E V (some k) o j = V (some k) o j + (((V none o j).val : ℕ) : ZMod (q (some k)))
    from rfl, map_add, map_natCast]

theorem elliptic_crt_none_component (E : main_structure_spectral_character_approximation L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (r : ℕ) (o : product_finite_type) :
    E.matrix_transformed_family (option_matrix μ) r X none o = E.lift_to_power r (X none) o := by
  simp only [main_structure_spectral_character_approximation.matrix_transformed_family, main_structure_spectral_character_approximation.option_matrix]
  rw [Finset.sum_eq_single none]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem elliptic_crt_some_component (E : main_structure_spectral_character_approximation L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (r : ℕ) (k : μ) (o : product_finite_type) :
    E.matrix_transformed_family (option_matrix μ) r X (some k) o = E.lift_to_power r (X (some k)) o + E.lift_to_power r (X none) o := by
  simp only [main_structure_spectral_character_approximation.matrix_transformed_family, main_structure_spectral_character_approximation.option_matrix]
  rw [Fintype.sum_option]
  simp only [reduceCtorEq, false_or, ne_eq, not_false_eq_true, true_and, ite_true, one_smul, Option.some.injEq]
  rw [Finset.sum_eq_single k]
  · simp [add_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem outer_measure_monotone_crt_zmod_function_equivalences {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono (fun o ho => h o ho)

theorem density_subadditive_union (A B : product_finite_type → Prop) : probability_x (fun o => A o ∨ B o) ≤ probability_x A + probability_x B :=
  measureReal_union_le _ _

end spectral_character_approximation.main_structure_spectral_character_approximation.elliptic_crt_lift

end
