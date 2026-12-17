module
public import Proofs.multivar_poly_vanishing

public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

variable {ι : Type}

private theorem coeff_natAbs_le_two_pow_degree_bound {g : ℕ} {q : MvPolynomial ι ℤ} (hq : bounded_height_number_field_structure g q)
    (m : ι →₀ ℕ) : (q.coeff m).natAbs ≤ 2 ^ g := by
  refine le_trans ?_ hq.2
  by_cases hm : m ∈ q.support
  · exact Finset.single_le_sum (f := fun a => (q.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, Int.natAbs_zero]
    exact Nat.zero_le _

private theorem support_exponent_bounded_by_g {g : ℕ} {q : MvPolynomial ι ℤ} (hq : bounded_height_number_field_structure g q)
    {m : ι →₀ ℕ} (hm : m ∈ q.support) (i : ι) : m i ≤ g :=
  (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree q i).trans hq.1)

private def fin_fun_to_finsupp {g : ℕ} [Finite ι] (e : ι → Fin (g + 1)) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e i

private def coeff_eval_map (g : ℕ) [Finite ι] (q : MvPolynomial ι ℤ) : (ι → Fin (g + 1)) → ℤ :=
  fun e => q.coeff (fin_fun_to_finsupp e)

private theorem coeff_eval_injective (g : ℕ) [Finite ι] :
    Set.InjOn (coeff_eval_map g) {q : MvPolynomial ι ℤ | bounded_height_number_field_structure g q} := by
  intro q hq q' hq' h
  ext m
  by_cases hm : ∀ i, m i ≤ g
  · have key := congrFun h fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    have exp_nilpotent_intertiner : fin_fun_to_finsupp (fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (g + 1))) = m := by
      ext i
      rfl
    dsimp only [coeff_eval_map] at key
    rwa [exp_nilpotent_intertiner] at key
  · obtain ⟨i, hi⟩ := not_forall.mp hm
    rw [notMem_support_iff.mp fun h' => hi (support_exponent_bounded_by_g hq h' i),
      notMem_support_iff.mp fun h' => hi (support_exponent_bounded_by_g hq' h' i)]

private theorem coeff_vector_in_piFinset {g : ℕ} [Fintype ι] [DecidableEq ι] {q : MvPolynomial ι ℤ}
    (hq : bounded_height_number_field_structure g q) :
    coeff_eval_map g q ∈ Fintype.piFinset fun _ => Finset.Icc (-2 ^ g : ℤ) (2 ^ g) := by
  refine Fintype.mem_piFinset.mpr fun e => Finset.mem_Icc.mpr (abs_le.mp ?_)
  rw [← Int.natCast_natAbs]
  exact_mod_cast coeff_natAbs_le_two_pow_degree_bound hq _

private theorem piFinset_card_formula_ball_containment_transcendence (g : ℕ) [Fintype ι] [DecidableEq ι] :
    (Fintype.piFinset fun _ : ι → Fin (g + 1) => Finset.Icc (-2 ^ g : ℤ) (2 ^ g)).card =
      (2 ^ (g + 1) + 1) ^ ((g + 1) ^ card ι) := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Int.card_Icc]
  have : (2 ^ g + 1 - -2 ^ g : ℤ) = ((2 ^ (g + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

private theorem count_scaled {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {c g : ℕ} (hc : c ≤ g) :
    (2 ^ (g + 1) + 1) ^ ((g + 1) ^ c) ≤ G (G g) := by
  have h1 : 2 ^ (g + 1) ≤ (g + 2) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
  have h2 : 1 ≤ (g + 2) ^ (g + 1) := Nat.one_le_pow _ _ (by omega)
  have hbase : 2 ^ (g + 1) + 1 ≤ (g + 2) ^ (g + 2) := by
    rw [pow_succ (g + 2) (g + 1)]
    nlinarith
  have exp_nilpotent_intertiner : (g + 1) ^ c ≤ (g + 2) ^ (g + 2) :=
    calc (g + 1) ^ c ≤ (g + 1) ^ g := Nat.pow_le_pow_right (Nat.succ_pos g) hc
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hg := hG.2 g
  calc (2 ^ (g + 1) + 1) ^ ((g + 1) ^ c) ≤ (G g + 2) ^ ((g + 1) ^ c) :=
        Nat.pow_le_pow_left (by omega) _
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G g) := hG.2 _

theorem lift_preserves_property_e_ball_containment_transcendence_2 : lift_preserves_property_e_ball_containment_transcendence_3 := by
  intro G G' hGG' ι _ g hc
  classical
  have hmaps : Set.MapsTo (coeff_eval_map g) {q : MvPolynomial ι ℤ | bounded_height_number_field_structure g q}
      (↑(Fintype.piFinset fun _ : ι → Fin (g + 1) => Finset.Icc (-2 ^ g : ℤ) (2 ^ g)) :
        Set ((ι → Fin (g + 1)) → ℤ)) :=
    fun _ hq => Finset.mem_coe.mpr (coeff_vector_in_piFinset hq)
  have hfin := Set.Finite.of_injOn hmaps (coeff_eval_injective g) (Finset.finite_toSet _)
  refine ⟨hfin.toFinset, ?_, fun q hq => hfin.mem_toFinset.mpr hq⟩
  have fiber_product_construction : id ≤ G := fun b => (Nat.le_self_pow (by omega) b).trans
    ((Nat.pow_le_pow_left (by omega) _).trans (hGG'.1.2 b))
  rw [← Set.ncard_eq_toFinset_card _ hfin]
  calc _ ≤ _ := Set.ncard_le_ncard_of_injOn _ hmaps (coeff_eval_injective g)
    _ = _ := by rw [Set.ncard_coe_finset, piFinset_card_formula_ball_containment_transcendence]
    _ ≤ G (G g) := count_scaled hGG'.1 hc
    _ ≤ G' g := (Function.id_le_iterate_of_id_le fiber_product_construction 97 (G (G g))).trans (hGG'.2 g)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
