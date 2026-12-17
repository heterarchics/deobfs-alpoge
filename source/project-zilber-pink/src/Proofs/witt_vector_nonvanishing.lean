import Proofs.witt_vector_frobenius_4

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace xi_zeta_witt_vector_nonvanishing
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

theorem linear_combination_zeta_preservation {A : Type} [Fintype A] [DecidableEq A] {Z : A → saturation_set → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    proper_analytic_action_data fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact one_point_weighted_sum_probabilistic_independence_bounds.comp (probabilistic_independence_bounds.surjective_add_hom_is_measurable f hf)

theorem identity_matrix_nonvanishing : matrix_factorization_of_submodule (1 : Matrix Unit Unit (witt_vector_over_Zp p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem two_row_matrix_nonvanishing {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → witt_vector_over_Zp p) (hr : r a = 1) :
    matrix_factorization_of_submodule (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (witt_vector_over_Zp p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → witt_vector_over_Zp p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold matrix_factorization_of_submodule
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by simpa [hr, Pi.single_apply, hab] using ha
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ}

theorem character_sum_linear_form_eq (F : encoding_properties ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → saturation_set → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : witt_vector_over_Zp p)) d = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d one_point_weighted_sum_probabilistic_independence_bounds (linear_combination_zeta_preservation one_point_weighted_sum_probabilistic_independence_bounds L ha) identity_matrix_nonvanishing
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (linear_combination_zeta_preservation one_point_weighted_sum_probabilistic_independence_bounds L ha)] at h
  rw [h]
  rfl

theorem xi_row_replacement (F : encoding_properties ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → saturation_set → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data fun ω α => Z α ω) (r s : A → witt_vector_over_Zp p) (hw : matrix_factorization_of_submodule (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) = ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i → (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
    fun q hq => Pi.single_eq_of_ne (fun e => hq ⟨(), by rw [e]; rfl⟩) _
  rw [F.sub Z _ i _ one_point_weighted_sum_probabilistic_independence_bounds hw hz]
  congr 1
  funext q
  rcases q with ⟨⟨⟩, k⟩
  by_cases e : k = j
  · subst e
    simp only [i, Pi.single_eq_same]
    exact Pi.single_eq_same (M := fun _ : Fin 2 × Fin n => ℝ≥0) ((0 : Fin 2), k) 1
  · simp [e, i]

theorem xi_reduces_to_single_zeta (F : encoding_properties ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → saturation_set → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} {t : positive_valuation_set p} (w : Matrix Unit A (witt_vector_over_Zp p))
    (ha : w () a = 1) (hb : w () b = (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) (j : Fin n) (hj : (j : ℕ) < c) :
    ξ Z w (Pi.single ((), j) 1) = ζ (fun _ : Unit => Z a) (Pi.single ((), j) 1) := by
  have fr := two_row_matrix_nonvanishing hab (w ()) ha
  have fr' := two_row_matrix_nonvanishing (p := p) hab (Pi.single a 1) (by simp)
  have hw : w = Matrix.of fun _ : Unit => w () := by
    ext u l
    rfl
  have h_pos_zero_two : ∀ k, tag_of (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + c) ≤
      tag_of (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold tag_of
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.apply_equiv_x Z (Matrix.of ![w (), Pi.single b 1]) _ 0 1 c (-WittVector.teichmuller p t) (by decide) one_point_weighted_sum_probabilistic_independence_bounds fr h_pos_zero_two
  have row : (Matrix.of ![w (), Pi.single b 1]).updateRow 0
      ((Matrix.of ![w (), Pi.single b 1]) 0 + ((p : witt_vector_over_Zp p) ^ c * -WittVector.teichmuller p t) •
        (Matrix.of ![w (), Pi.single b 1]) 1) = Matrix.of ![Pi.single a 1, Pi.single b 1] := by
    ext α l
    fin_cases α
    · simp only [Matrix.updateRow_self, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases la : l = a
      · subst la
        simp [ha, hab]
      by_cases lb : l = b
      · subst lb
        simp [hb, la]
      · simp [h0 l la lb, la, lb]
    · simp
  rw [row] at sh
  rw [hw, ← xi_row_replacement F one_point_weighted_sum_probabilistic_independence_bounds _ _ fr, ← sh, xi_row_replacement F one_point_weighted_sum_probabilistic_independence_bounds _ _ fr']
  have e : (Matrix.of fun _ : Unit => (Pi.single a 1 : A → witt_vector_over_Zp p)) =
      Matrix.of fun _ β => (((Pi.single a (1 : ℤ) : A → ℤ) β : ℤ) : witt_vector_over_Zp p) := by
    ext u l
    by_cases la : l = a
    · subst la
      simp
    · simp [la]
  rw [e, character_sum_linear_form_eq F one_point_weighted_sum_probabilistic_independence_bounds _ (a := a) (by simp)]
  congr 2
  funext u ω
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem xi_divisibility_by_torus_element (F : encoding_properties ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → saturation_set → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} (u : (positive_valuation_set p)ˣ) (w : Matrix Unit A (witt_vector_over_Zp p))
    (ha : w () a = 1) (hb : w () b = (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p (u : positive_valuation_set p))
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) {N : filtration_pair W.M} (hN : norm_compatibility_condition ζ ξ Z b N) (d : Unit × Fin n → ℝ≥0) :
    cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub (N.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D u)) •
        ζ (fun _ : Unit => fun ω => ∑ β, ((Pi.single a 1 + p ^ c • Pi.single b 1 : A → ℤ) β : ZMod (p ^ n)) * Z β ω) d)
      (ξ Z w d) := by
  set L : A → ℤ := Pi.single a 1 + p ^ c • Pi.single b 1
  have hL : L a = 1 := by simp [L, hab]
  have fr : matrix_factorization_of_submodule (Matrix.of fun (_ : Unit) β => (L β : witt_vector_over_Zp p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    have := congrFun h a
    simp [hL] at this
  have sc : teichmuller_column_update_algebraic_number_theory_minkowski_2 b u (Matrix.of fun (_ : Unit) β => (L β : witt_vector_over_Zp p)) = w := by
    ext v l
    rcases v with ⟨⟩
    by_cases lb : l = b
    · subst lb
      simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, L, hb, Pi.single_apply, hab.symm, mul_comm]
    by_cases la : l = a
    · subst la
      simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, L, ha, lb]
    · simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, L, h0 l la lb, la, lb]
  have h := hN.2 (Matrix.of fun (_ : Unit) β => (L β : witt_vector_over_Zp p)) d u fr
  rw [sc] at h
  rw [← character_sum_linear_form_eq F one_point_weighted_sum_probabilistic_independence_bounds L hL d]
  exact h

end Rule

theorem separation_under (lim : p_adic_separation_and_convergence) {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : cauchy_seq_witt_vector p x y) (hx' : cauchy_seq_witt_vector p x' y')
    (Z_satisfies_relation : ∃ C : ℝ, ∀ᶠ D in atTop, witt_congruence_pair (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := Z_satisfies_relation
  obtain ⟨c', hc'⟩ := hx'
  have hy' : cauchy_seq_witt_vector p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

theorem equidistributed_constant_extension {A : Type} [Fintype A] [DecidableEq A] {Z : A → saturation_set → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data fun ω α => Z α ω)
    (a : A) : proper_analytic_action_data fun ω (_ : Unit) => Z a ω := by
  have h := linear_combination_zeta_preservation one_point_weighted_sum_probabilistic_independence_bounds (Pi.single a 1) (a := a) (by simp)
  convert h using 3 with ω u
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

section Dense
variable [NeZero p] {D : dense_data_structure W} (S : zeta_measure_structure D) (U : Set ℝ) [W.IsDense]

theorem teichmuller_lift_compatibility (hγ : polynomial_function_family p (indicator_nnreal_module_map_teichmuller U)) {m o : ℕ} (ho : o < m + 1) {L : saturation_set → ZMod (p ^ (m + 1))}
    (hL : proper_analytic_action_data fun ω (_ : Unit) => L ω) :
    S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (o + 1) (fun _ : Unit => fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (L ω)) (Pi.single ((), Fin.last o) 1) =
      S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : proper_analytic_action_data fun ω (_ : Unit) => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (L ω) :=
    truncation_preserves_property_module_map_teichmuller hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.single_support_cone_pairing_decomposition hγ hL', S.single_support_cone_pairing_decomposition hγ hL, Fin.val_last]
  rw [← S.G_up_compatibility (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end xi_zeta_witt_vector_nonvanishing

end bounded_height_framework.algebraic_number_theory_minkowski
