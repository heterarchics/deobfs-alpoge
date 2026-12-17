module

public import Proofs.shifted_convolution_exponent
public import Proofs.ultrafilter_limit_bounds_2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_correlation_flat_eval

variable {A B ι κ : Type} {F F' : Flat} {s G : ℝ}

theorem involution_is_involutive_equivalence_correlation_flat_eval (p : grid_pair) : negate_second_coord (negate_second_coord p) = p := by
  ext i; fin_cases i <;> simp [negate_second_coord]

theorem involution_is_linear (t : ℝ) (p : grid_pair) : negate_second_coord (t • p) = t • negate_second_coord p := by
  ext i; fin_cases i <;> simp [negate_second_coord]

theorem involution_is_idempotent (e : weighted_family A) : e.swap_parity_below_bound.swap_parity_below_bound = e := by
  cases e; simp [weighted_family.swap_parity_below_bound, involution_is_involutive_equivalence_correlation_flat_eval]

theorem involution_commutes_with_scaling (e : weighted_family A) (t : ℝ) : (e.scaling t).swap_parity_below_bound = e.swap_parity_below_bound.scaling t := by
  unfold weighted_family.swap_parity_below_bound weighted_family.scaling; congr 1; funext l; exact involution_is_linear t _

theorem involution_commutes_with_mul (e : weighted_family A) (f : weighted_family B) : (e.mul f).swap_parity_below_bound = e.swap_parity_below_bound.mul f.swap_parity_below_bound := by
  unfold weighted_family.swap_parity_below_bound weighted_family.mul; congr 1; funext l; rcases l with l | l <;> rfl

theorem scale_zero_id (e : weighted_family A) : e.up 0 = e := by
  cases e; simp [weighted_family.up]

theorem eqv_is_reflexive (e : weighted_family A) : e.Eqv e := ⟨.identity_2 e, .identity_2 e⟩

theorem equiv_symm_inner_product_convergence {e e' : weighted_family A} (h : e.Eqv e') : e'.Eqv e := ⟨h.2, h.1⟩

theorem equiv_trans_inner_product_convergence {e e' e'' : weighted_family A} (h : e.Eqv e') (h' : e'.Eqv e'') : e.Eqv e'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

theorem eqv_preserved_under_up {e e' : weighted_family A} (h : e.Eqv e') (c : ℝ) : (e.up c).Eqv (e'.up c) :=
  ⟨h.1.up le_rfl, h.2.up le_rfl⟩

theorem equivalence_product {e e' : weighted_family A} {f f' : weighted_family B} (h : e.Eqv e') (h' : f.Eqv f') :
    (e.mul f).Eqv (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem eqv_implies_proj_property {e : weighted_family A} (h : e.witt_vector_construction) : e.swap_parity_below_bound.witt_vector_construction :=
  ⟨h.1.swap_parity_below_bound.trans weighted_family.equiv_neg_type.1, weighted_family.equiv_neg_type.2.trans h.2.swap_parity_below_bound⟩

theorem ex_respects_eqv (hG : 0 < G) {t t' u u' : weighted_family A} (ht : t.Eqv t') (hu : u.Eqv u') :
    (pair_height_add s t u).ex F G = (pair_height_add s t' u').ex F G :=
  le_antisymm ((bilinear_form_congr ht.1 hu.1).ex_plus_one_le_2n_plus_51 F hG) ((bilinear_form_congr ht.2 hu.2).ex_plus_one_le_2n_plus_51 F hG)

theorem ex_respects_eqv_families (hG : 0 < G) {b b' : κ → weighted_family A} {a a' : ι → weighted_family A}
    (hb : ∀ k, (b k).Eqv (b' k)) (ha : ∀ i, (a i).Eqv (a' i)) (m : Matrix κ ι ℚ) :
    (onepoint_action s b a m).ex F G = (onepoint_action s b' a' m).ex F G :=
  le_antisymm ((matrix_form_congr (fun k => (hb k).1) (fun i => (ha i).1) m).ex_plus_one_le_2n_plus_51 F hG)
    ((matrix_form_congr (fun k => (hb k).2) (fun i => (ha i).2) m).ex_plus_one_le_2n_plus_51 F hG)

theorem ex_symmetry_under_involution (hm : flat_second_coordinate_negation_equivalence F F') (t u : weighted_family A) :
    (pair_height_add s t u.swap_parity_below_bound).ex F G = (pair_height_add s u t.swap_parity_below_bound).ex F' G := by
  rw [← matrix_form_unit_reduction, ← matrix_form_unit_reduction, matrix_form_duality hm]
  simp only [involution_is_idempotent, Matrix.transpose_one]

theorem ex_monotone_in_first_arg (hG : 0 < G) {τ : weighted_family A} (hτ : τ.power_param F ≤ 0) (u : weighted_family A) :
    (pair_height_add s τ u).ex F G ≤ (pair_height_add s (weighted_family.pair_bounded A) u).ex F G := by
  have h1 : ((pair_height_add 0 τ (weighted_family.pair_bounded A)).shift !₂[0, s]).ex F G ≤ 1 := by
    unfold flat_instance_indexed_norm_entropy_fiber.ex
    split_ifs with h
    · exact zero_le_one
    · rw [flat_instance_indexed_norm_entropy_fiber.integral_shift_invariant F (pair_height_add 0 τ (weighted_family.pair_bounded A)) h]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hτ hG.le)
  calc (pair_height_add s τ u).ex F G ≤ _ := (shifted_convolution_special_case s τ u).ex_plus_one_le_2n_plus_51 F hG
    _ = _ := flat_instance_indexed_norm_entropy_fiber.ex_mul_of_mem F _ _
    _ ≤ (pair_height_add s (weighted_family.pair_bounded A) u).ex F G * 1 :=
      mul_le_mul_of_nonneg_left h1 (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 F G _)
    _ = _ := mul_one _

theorem tendsto_snd_product_filter {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) :
    Tendsto Prod.snd (ultrafilter_prod 𝒟 𝒱 : Filter (D × S)) 𝒱 := by
  rw [tendsto_iff_forall_eventually_mem]
  exact fun _ hs => product_ultrafilter_eventually.2 (.of_forall fun _ => hs)

theorem filter_le_at_top : (big_theorem : Filter ℕ) ≤ atTop :=
  hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le

variable {C R : Type} (r : finite_generation_bound C R)

theorem commutation_of_embedded_elements (c : C) (k : R) : r.swap_parity_below_bound.one_2 ⟨c, 0⟩ ⟨k, 0⟩ = r.one_2 ⟨k, 0⟩ ⟨c, 0⟩ := by
  simp [matrix_norm_structure_indexed_norm_entropy_fiber.one_2, matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, Tag.neg_2, Function.comp_def]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_correlation_flat_eval
