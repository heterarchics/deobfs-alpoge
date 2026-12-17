import Proofs.manifold_chart_structure
import Proofs.inner_product_integral_form

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace gauge_derivative_and_inner_product
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V) {f g : E n → V} {y : E n}
theorem gauge_derivative_additive (h : DifferentiableAt ℝ f y) (h' : DifferentiableAt ℝ g y) : G.vec_val_eq_is_prop (f + g) y = G.vec_val_eq_is_prop f y + G.vec_val_eq_is_prop g y := by
  have a : ∀ j, primrec_list_int_get j (f + g) y = primrec_list_int_get j f y + primrec_list_int_get j g y ∧ power_basis_from_adjoin j (f + g) y = power_basis_from_adjoin j f y + power_basis_from_adjoin j g y := fun j => by
    simp only [primrec_list_int_get, power_basis_from_adjoin, fderiv_add h h', ContinuousLinearMap.add_apply]
    constructor <;> module
  simp only [clifford_module_structure.vec_val_eq_is_prop, clifford_module_structure.a_evaluation, clifford_module_structure.b_evaluation, (a _).1, (a _).2, map_add, Finset.sum_add_distrib]
  abel
theorem gauge_derivative_scalar_mul (c : ℂ) (h : DifferentiableAt ℝ f y) : G.vec_val_eq_is_prop (c • f) y = c • G.vec_val_eq_is_prop f y := by
  have a : ∀ j, primrec_list_int_get j (c • f) y = c • primrec_list_int_get j f y ∧ power_basis_from_adjoin j (c • f) y = c • power_basis_from_adjoin j f y := fun j => by
    simp only [primrec_list_int_get, power_basis_from_adjoin, fderiv_const_smul h c, ContinuousLinearMap.smul_apply]
    constructor <;> module
  simp only [clifford_module_structure.vec_val_eq_is_prop, clifford_module_structure.a_evaluation, clifford_module_structure.b_evaluation, (a _).1, (a _).2, map_smul, smul_add, Finset.smul_sum]
end gauge_derivative_and_inner_product

theorem main_implication_chain_spectral_sl2_analytic_4 : extended_hypotheses_spectral_sl2_analytic_3 → exists_measure → exists_presentation_x := by
  intro K atom_2 n V _ _ _ G Z
  obtain ⟨μ, hμ⟩ := atom_2 n Z
  have := hμ.1
  have := hμ.2.1
  obtain ⟨-, r2, real_inequality_convexity, -⟩ := K.D2 n V G Z
  obtain ⟨-, t2, -, symplectic_action_implies_matrix_en, -⟩ := K.ring_hom_valuation_descend n V G Z
  have sc : ∀ x : Z.M, smooth_chart_with_positive_determinant (chartAt (E n) x) := fun x => ((K.D1 n Z).1 _ (Z.c_prime_is_valid x)).1
  have sum_is_type_fn : ∀ u : Z.M → V, locally_smooth_on_charts (G.rep u) ↔ ∀ x, ContDiffAt ℝ ∞ (G.rep u (chartAt (E n) x)) (chartAt (E n) x x) := fun u =>
    ⟨fun h x => ((real_inequality_convexity u h).2 _ (sc x) _ (mem_chart_target _ x)).1, fun h => r2 u fun x => ⟨_, sc x, mem_chart_source _ x, h x⟩⟩
  have addition_is_invariant : ∀ (u v : Z.M → V) c, G.rep (u + v) c = G.rep u c + G.rep v c := fun u v c => funext fun y => map_add (G.Γ (toP c y)) _ _
  have real_span_lie : ∀ (a : ℂ) (u : Z.M → V) c, G.rep (a • u) c = a • G.rep u c := fun a u c => funext fun y => map_smul (G.Γ (toP c y)) _ _
  let W : Submodule ℂ (Z.M → V) :=
    { carrier := {u | locally_smooth_on_charts (G.rep u)}
      add_mem' := fun {u v} p q => (sum_is_type_fn _).2 fun x => by rw [addition_is_invariant]; exact ((sum_is_type_fn u).1 p x).add ((sum_is_type_fn v).1 q x)
      zero_mem' := (sum_is_type_fn _).2 fun x => contDiffAt_const.congr_of_eventuallyEq (.of_forall fun y => map_zero (G.Γ (toP _ y)))
      smul_mem' := fun a u p => (sum_is_type_fn _).2 fun x => by rw [real_span_lie]; exact ((sum_is_type_fn u).1 p x).const_smul a }
  have rel_iff_char_equiv : ∀ (u : W) x, DifferentiableAt ℝ (G.rep u.1 (chartAt (E n) x)) (chartAt (E n) x x) := fun u x =>
    ((sum_is_type_fn _).1 u.2 x).differentiableAt (by simp)
  let d : W →ₗ[ℂ] W :=
    { toFun := fun u => ⟨G.matrix_fderiv u.1, (real_inequality_convexity _ u.2).1⟩
      map_add' := fun u v => Subtype.ext (funext fun x => (congrArg (G.vec_val_eq_is_prop · _) (addition_is_invariant u.1 v.1 _)).trans (gauge_derivative_and_inner_product.gauge_derivative_additive G (rel_iff_char_equiv u x) (rel_iff_char_equiv v x)))
      map_smul' := fun a u => Subtype.ext (funext fun x => (congrArg (G.vec_val_eq_is_prop · _) (real_span_lie a u.1 _)).trans (gauge_derivative_and_inner_product.gauge_derivative_scalar_mul G a (rel_iff_char_equiv u x))) }
  have sg : ∀ u : Z.M → V, locally_smooth_on_charts (G.rep u) → locally_smooth_on_charts (G.rep fun x => G.σ (Z.g x) (u x)) := fun u p => (sum_is_type_fn _).2 fun x =>
    (gauge_derivative_and_inner_product.primrec_fst_of_tuple (((t2 _ (sc x) _ (mem_chart_target _ x)).1 _).1 (symplectic_action_implies_matrix_en (fun x => G.σ (Z.g x)) (by simp))) ((sum_is_type_fn u).1 p x)).congr_of_eventuallyEq
      (eventually_of_mem (chart_target_mem_nhds _ x) fun y m => ((t2 _ (sc x) y m).1 fun x => G.σ (Z.g x)).2.1 u)
  have dt : ∀ x, ∃ r : ℝ, 0 < r ∧ (Z.g x).det = r := fun x =>
    ⟨_, (Complex.pos_iff.1 (Z.pos x).det_pos).1, Complex.ext rfl (Complex.pos_iff.1 (Z.pos x).det_pos).2.symm⟩
  obtain ⟨S, _, _, e, he⟩ := gauge_derivative_and_inner_product.ex μ W (fun x u v => G.q u (G.σ (Z.g x) v) / (Z.g x).det) (fun x u u' v => by simp [add_div])
    (fun x c u v => by simp [mul_div_assoc]) (fun x u v => by
      obtain ⟨r, -, q⟩ := dt x
      rw [map_div₀, G.star_q_symm, (K.dvr_uniformizer_order n V G _ (Z.pos x)).2.1, q, Complex.conj_ofReal]) (fun x u u0 => by
      obtain ⟨r, poly_f, q⟩ := dt x
      rw [q, Complex.div_ofReal_re]
      exact div_pos ((K.dvr_uniformizer_order n V G _ (Z.pos x)).2.2.1 u u0) poly_f) fun s p s' p' => ((K.compact_form_uniform_bounds n V G Z).1 s _ p (sg s' p')).1
  exact ⟨{ μ := μ, atom_2 := hμ, S := S, ι := W.subtype ∘ₗ e.toLinearMap, inj := Subtype.val_injective.comp e.injective
           range := fun u => ⟨fun ⟨s, q⟩ => q ▸ (e s).2, fun p => ⟨e.symm ⟨u, p⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
           inner := he, d := e.symm.toLinearMap ∘ₗ d ∘ₗ e.toLinearMap
           d_eq := fun s => congrArg Subtype.val (e.apply_symm_apply (d (e s))) }⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
