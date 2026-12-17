import Proofs.witt_operator_conjecture

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace witt_vector_character_sum
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem coeff_zero_congruent_mod_p_pow {i : ℕ} (hi : i ≠ 0) {x y : witt_vector_over_Zp p} (h : (p : witt_vector_over_Zp p) ^ i ∣ x - y) : x.coeff 0 = y.coeff 0 := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg WittVector.constantCoeff hc
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hi, zero_mul, sub_eq_zero] at e
  exact e

theorem unit_iff_coeff_zero_ne_zero {z : ℤ} (hz : ((z : witt_vector_over_Zp p)).coeff 0 ≠ 0) (N : ℕ) : IsUnit (z : ZMod (p ^ (N + 1))) := by
  have hz' : (z : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := by
    have e : ((z : witt_vector_over_Zp p)).coeff 0 = (z : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := map_intCast (WittVector.constantCoeff (p := p) (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) z
    rwa [e] at hz
  rw [probabilistic_independence_bounds.is_unit_iff_digit_zero_ne_zero, probabilistic_independence_bounds.zmod_digit_extraction, pow_zero, Nat.div_one, ZMod.natCast_val,
    ZMod.cast_intCast (dvd_pow_self p N.succ_ne_zero)]
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hz' ((CharP.intCast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p z).2 h0)

theorem character_sum_unit_factor {A : Type} [Fintype A] [DecidableEq A] {Z : A → product_finite_type → ZMod (p ^ n)}
    (morphism_evaluation_at_points : uniform_random_variable fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) :
    uniform_random_variable fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (↑ha.unit⁻¹ * y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, ← mul_assoc,
      ha.mul_val_inv, one_mul]⟩
  exact morphism_evaluation_at_points.comp (probabilistic_independence_bounds.surj_hom_preserves_independence f hf)

theorem identity_matrix_nonvanishing : matrix_submodule_retraction (1 : Matrix Unit Unit (witt_vector_over_Zp p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem matrix_det_nonzero_two_row {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → witt_vector_over_Zp p) (hr : (r a).coeff 0 ≠ 0) :
    matrix_submodule_retraction (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (witt_vector_over_Zp p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → witt_vector_over_Zp p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold matrix_submodule_retraction
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply, hab, ite_false,
      WittVector.zero_coeff, mul_zero, add_zero] at ha
    exact (mul_eq_zero.1 ha).resolve_right hr
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ}

theorem character_sum_linear_form_eq (F : encoding_properties ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → product_finite_type → ZMod (p ^ n)}
    (morphism_evaluation_at_points : uniform_random_variable fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : witt_vector_over_Zp p)) d = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d morphism_evaluation_at_points (character_sum_unit_factor morphism_evaluation_at_points L ha) identity_matrix_nonvanishing
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (character_sum_unit_factor morphism_evaluation_at_points L ha)] at h
  rw [h]
  rfl

theorem xi_row_replacement (F : encoding_properties ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → product_finite_type → ZMod (p ^ n)}
    (morphism_evaluation_at_points : uniform_random_variable fun ω α => Z α ω) (r s : A → witt_vector_over_Zp p) (hw : matrix_submodule_retraction (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) = ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i → (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
    fun q hq => Pi.single_eq_of_ne (fun e => hq ⟨(), by rw [e]; rfl⟩) _
  rw [F.sub Z _ i _ morphism_evaluation_at_points hw hz]
  congr 1
  funext q
  rcases q with ⟨⟨⟩, k⟩
  by_cases e : k = j
  · subst e
    simp only [i, Pi.single_eq_same]
    exact Pi.single_eq_same (M := fun _ : Fin 2 × Fin n => ℝ≥0) ((0 : Fin 2), k) 1
  · simp [e, i]

theorem character_sum_invariant_mod_p_pow (F : encoding_properties ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → product_finite_type → ZMod (p ^ n)}
    (morphism_evaluation_at_points : uniform_random_variable fun ω α => Z α ω) {a b : A} (hab : a ≠ b) (r : A → witt_vector_over_Zp p) (hr : (r a).coeff 0 ≠ 0) (x : witt_vector_over_Zp p)
    {i : ℕ} (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => r + ((p : witt_vector_over_Zp p) ^ i * x) • Pi.single b 1) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  have hr' : ((r + ((p : witt_vector_over_Zp p) ^ i * x) • Pi.single b 1 : A → witt_vector_over_Zp p) a).coeff 0 ≠ 0 := by
    simpa [Pi.single_apply, hab] using hr
  have h_pos_zero_two : ∀ k, tag_of (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + i) ≤
      tag_of (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold tag_of
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.shear_map Z (Matrix.of ![r, Pi.single b 1]) _ 0 1 i x (by decide) morphism_evaluation_at_points (matrix_det_nonzero_two_row hab r hr) h_pos_zero_two
  have row : (Matrix.of ![r, Pi.single b 1]).updateRow 0
      ((Matrix.of ![r, Pi.single b 1]) 0 + ((p : witt_vector_over_Zp p) ^ i * x) • (Matrix.of ![r, Pi.single b 1]) 1) =
      Matrix.of ![r + ((p : witt_vector_over_Zp p) ^ i * x) • Pi.single b 1, Pi.single b 1] := by
    ext α l
    fin_cases α <;> simp
  rw [row] at sh
  rw [← xi_row_replacement F morphism_evaluation_at_points _ _ (matrix_det_nonzero_two_row hab r hr), ← sh, xi_row_replacement F morphism_evaluation_at_points _ _ (matrix_det_nonzero_two_row hab _ hr')]

theorem character_sum_congruence_reduction (F : encoding_properties ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → product_finite_type → ZMod (p ^ n)}
    (morphism_evaluation_at_points : uniform_random_variable fun ω α => Z α ω) (w : A → witt_vector_over_Zp p) (r : A → ℤ) {k₀ : A} (hk₀ : (w k₀).coeff 0 ≠ 0) {i : ℕ}
    (hi : i ≠ 0) (hwr : ∀ k, (p : witt_vector_over_Zp p) ^ i ∣ w k - r k) (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ β => (r β : witt_vector_over_Zp p)) (Pi.single ((), j) 1) := by
  have hc : IsUnit (w k₀) := WittVector.isUnit_of_coeff_zero_ne_zero _ hk₀
  have hrc : ((r k₀ : witt_vector_over_Zp p)).coeff 0 = (w k₀).coeff 0 := (coeff_zero_congruent_mod_p_pow hi (hwr k₀)).symm
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : witt_vector_over_Zp p, w k₀ * v = 1 := ⟨_, hc.mul_val_inv⟩
  obtain ⟨u, h_u_exists_2⟩ : ∃ u : witt_vector_over_Zp p, u = (r k₀ : witt_vector_over_Zp p) * v := ⟨_, rfl⟩
  have huc : u * w k₀ = r k₀ := by rw [h_u_exists_2, mul_assoc, mul_comm v, boolean_component_weight, mul_one]
  have hu : IsUnit u := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero u fun h0 => hk₀ ?_
    have e := congrArg WittVector.constantCoeff huc
    rw [map_mul] at e
    change u.coeff 0 * (w k₀).coeff 0 = ((r k₀ : witt_vector_over_Zp p)).coeff 0 at e
    rw [h0, zero_mul, hrc] at e
    exact e.symm
  have hw : matrix_submodule_retraction (Matrix.of fun _ : Unit => w) :=
    linearIndependent_unique_iff.2 fun h => hk₀ (by simpa using congrFun h k₀)
  have scale : ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) :=
    F.unit Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) (fun _ => u) morphism_evaluation_at_points hw fun _ => hu
  rw [← scale]
  have hd : ∀ k, (p : witt_vector_over_Zp p) ^ i ∣ (r k : witt_vector_over_Zp p) - u * w k := by
    intro k
    have e : (r k : witt_vector_over_Zp p) - u * w k = -(w k - r k) + (w k₀ - r k₀) * v * w k := by
      linear_combination (-(w k)) * h_u_exists_2 + (-(w k)) * boolean_component_weight
    rw [e]
    exact (hwr k).neg_right.add (((hwr k₀).mul_right _).mul_right _)
  choose y hy using hd
  obtain ⟨x, hx⟩ : ∃ x : A → witt_vector_over_Zp p, x = fun k => if k = k₀ then 0 else y k := ⟨_, rfl⟩
  have hx₀ : x k₀ = 0 := by simp [hx]
  have coeff_zero_ne_zero_2 : (u * w k₀).coeff 0 ≠ 0 := by
    rw [huc, hrc]
    exact hk₀
  have step : ∀ T : Finset A, ξ Z (Matrix.of fun _ : Unit =>
      (fun k => u * w k) + ∑ b ∈ T, ((p : witt_vector_over_Zp p) ^ i * x b) • Pi.single b 1) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert b T h_ball_bound_2 ih =>
      rw [Finset.sum_insert h_ball_bound_2, add_left_comm, add_comm (((p : witt_vector_over_Zp p) ^ i * x b) • Pi.single b 1)]
      by_cases hb : b = k₀
      · subst hb
        rw [hx₀, mul_zero, zero_smul, add_zero, ih]
      · have zero : (∑ b' ∈ T, ((p : witt_vector_over_Zp p) ^ i * x b') • (Pi.single b' 1 : A → witt_vector_over_Zp p)) k₀ = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun b' _ => ?_
          by_cases e : b' = k₀
          · subst e
            simp [hx₀]
          · simp [Ne.symm e]
        rw [character_sum_invariant_mod_p_pow F morphism_evaluation_at_points (Ne.symm hb) _ (by rw [Pi.add_apply, zero, add_zero]; exact coeff_zero_ne_zero_2) _ j hj, ih]
  rw [← step Finset.univ]
  congr 2
  funext _ k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hk : k = k₀
  · subst hk
    rw [hx₀, mul_zero, add_zero]
    exact huc
  · rw [show x k = y k by simp [hx, hk], ← hy k]
    ring

end Rule

theorem teichmuller_sum_mul_compat {A : Type} [Fintype A] {j N : ℕ} (h : j ≤ N) (L : A → ℤ) (Z : A → ZMod (p ^ N)) :
    probabilistic_independence_bounds.subgroup_map p j (∑ β, (L β : ZMod (p ^ N)) * Z β) = ∑ β, (L β : ZMod (p ^ j)) * probabilistic_independence_bounds.subgroup_map p j (Z β) := by
  simp only [probabilistic_independence_bounds.cast_zmod_eq_cast_hom h, map_sum, map_mul, map_intCast]

section Dense
variable [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} (S : zeta_function_structure D) (U : Set ℝ) [W.IsDense]

theorem teichmuller_lift_compatibility (hγ : approximation_transfer_3 p (indicator_nnreal_module_map_teichmuller U)) {m o : ℕ} (ho : o < m + 1) {L : product_finite_type → ZMod (p ^ (m + 1))}
    (hL : uniform_random_variable fun ω (_ : Unit) => L ω) :
    S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (o + 1) (fun _ : Unit => fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (L ω)) (Pi.single ((), Fin.last o) 1) =
      S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : uniform_random_variable fun ω (_ : Unit) => probabilistic_independence_bounds.subgroup_map p (o + 1) (L ω) :=
    teichmuller_lift_preserves_independence hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.fst_divisor_height_single hγ hL', S.fst_divisor_height_single hγ hL, Fin.val_last]
  rw [← S.S_G_up_compatibility (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end witt_vector_character_sum

open witt_vector_character_sum in
theorem witt_vector_compatibility_condition_holds : witt_vector_character_sum := by
  intro p _ _ W _ D S U lam m _ _ ok o ho ξ index_map_x hξ neg_varpi_le_xi A _ _ Z w morphism_evaluation_at_points hw hr
  choose r hr using hr
  obtain ⟨k₀, hk₀⟩ : ∃ k, (w () k).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact (linearIndependent_unique_iff.1 hw) (funext fun k => h k)
  have hrk : ((r k₀ : witt_vector_over_Zp p)).coeff 0 ≠ 0 := by
    rwa [← coeff_zero_congruent_mod_p_pow (Nat.succ_ne_zero o) (hr k₀)]
  have hZ' : uniform_random_variable fun ω α => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω) :=
    teichmuller_lift_preserves_independence morphism_evaluation_at_points (k := fun _ => o + 1) fun _ => by omega
  have low := neg_varpi_le_xi.1.1.congr (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω)) w (Matrix.of fun _ β => (r β : witt_vector_over_Zp p))
    (Pi.single ((), Fin.last o) 1) hZ' hw fun _ l => hr l
  have h1 := low.trans (character_sum_linear_form_eq neg_varpi_le_xi.2 hZ' r (unit_iff_coeff_zero_ne_zero hrk o) _)
  have h2 := (character_sum_congruence_reduction hξ.2 morphism_evaluation_at_points (w ()) r hk₀ (Nat.succ_ne_zero o) hr ⟨o, ho⟩ (by simp)).trans
    (character_sum_linear_form_eq hξ.2 morphism_evaluation_at_points r (unit_iff_coeff_zero_ne_zero hrk m) _)
  have e : (fun ω => ∑ β, (r β : ZMod (p ^ (o + 1))) * probabilistic_independence_bounds.subgroup_map p (o + 1) (Z β ω)) =
      fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (∑ β, (r β : ZMod (p ^ (m + 1))) * Z β ω) :=
    funext fun ω => (teichmuller_sum_mul_compat (by omega) r fun β => Z β ω).symm
  rw [e] at h1
  exact h1.trans ((teichmuller_lift_compatibility S U ok.pf ho (character_sum_unit_factor morphism_evaluation_at_points r (unit_iff_coeff_zero_ne_zero hrk m))).trans h2.symm)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
