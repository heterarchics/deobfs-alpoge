module
public import Proofs.derivation_height_nonvanishing
public import Proofs.algebraic_independence_approx
import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.master_implication_to
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable (S : number_field_setup)

private theorem const_is_identity (c : S.G.pointed_stalk_hom S.E) : S.const S.E c = c :=
  (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation c)).ext
    (by simpa using gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation c)

private def law_polynomial_eval (j : Fin S.G.n) (c : Fin (S.r + 1) → S.E) (l : Fin (S.r + 1)) :
    MvPolynomial (Fin (S.r + 1)) S.E :=
  aeval (Sum.elim X fun i => C (c i)) (S.G.law j l)

private theorem law_polynomial_eval_compat {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L]
    (j : Fin S.G.n) (c : Fin (S.r + 1) → S.E) (l : Fin (S.r + 1)) (v : Fin (S.r + 1) → L) :
    aeval v (law_polynomial_eval S j c l) = aeval (Sum.elim v fun i => algebraMap S.E L (c i)) (S.G.law j l) := by
  change ((aeval v).restrictScalars S.k) (law_polynomial_eval S j c l) = _
  rw [law_polynomial_eval, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext s
  cases s <;> simp

theorem perturbation_in_ideal {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) (h_le_smul_symm : transfer_of_algebraic_relation G)
    {g m : ℕ} {θ : S.k} (hS : S.setup_satisfies_conditions g θ) (hgm : g ≤ m) {Ω : Type} [Field Ω] [CharZero Ω]
        [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin
        (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.good_tuple_condition_transcendence_setup g P o ξ T) {x : S.G.pointed_stalk_hom S.E} {w : Fin
        (S.r + 1) → S.E}
    (hx : x.compatibility_condition_extension_data_boundedness w) (hgen : not_algebraically_independent_wrt_bound (G^[6] m) ξ T w) {u : S.G.pointed_stalk_hom S.E} {c : Fin (S.r + 1) → S.E}
        (hu : u.compatibility_condition_extension_data_boundedness c)
    (hc : ∀ l, bounded_algebraic_dependence m fun _ : Unit => c l)
        (hxu : x + u ∈ S.frobenius_twisted_vector P) : u ∈ S.stabilizer_subgroup_transcendence_setup P := by
  classical
  have hR : size_bound_class.number_field_p_adic_transfer G := hT.1.2.1
  have hr : S.r + 1 ≤ g := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1
  have hyT : AlgebraicIndependent ℚ fun t : T => ξ t :=
    (S.alg_indep_over_E_iff_Q _).1 hP.2.2.1
  set c' := (-u).1.rep
  have h_compat_bounded_7 : (-u).compatibility_condition_extension_data_boundedness c' := gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation _
  obtain ⟨j, l₀, hj⟩ := S.G.complete S.E x (-u) w c' hx h_compat_bounded_7
  have hj' : aeval w (law_polynomial_eval S j c' l₀) ≠ 0 := by
    rw [law_polynomial_eval_compat]
    simpa using hj
  have h_val_eq_2 : (x + u).compatibility_condition_extension_data_boundedness fun l => aeval w (law_polynomial_eval S j c' l) := by
    have h : (x - -u).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim w c') (S.G.law j l) :=
      S.G.sound S.E x (-u) w c' hx h_compat_bounded_7 j l₀ hj
    rw [sub_neg_eq_add] at h
    convert h using 2 with l
    rw [law_polynomial_eval_compat]
    simp
  have h_nonzero : aeval ξ (law_polynomial_eval S j c' l₀) ≠ 0 := fun h0 => hj' (hgen.1 _ h0)
  have h_mem_omega_2 : (S.const Ω (-u)).compatibility_condition_extension_data_boundedness fun l => algebraMap S.E Ω (c' l) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous _ h_compat_bounded_7
  have hη : (P + S.const Ω u).compatibility_condition_extension_data_boundedness fun l => aeval ξ (law_polynomial_eval S j c' l) := by
    have kernel_nonzero : aeval (Sum.elim ξ fun l => algebraMap S.E Ω (c' l)) (S.G.law j l₀) ≠ 0 := by
      rwa [← law_polynomial_eval_compat]
    have h : (P - S.const Ω (-u)).compatibility_condition_extension_data_boundedness fun l =>
        aeval (Sum.elim ξ fun l => algebraMap S.E Ω (c' l)) (S.G.law j l) :=
      S.G.sound Ω P _ ξ _ hP.2.1 h_mem_omega_2 j l₀ kernel_nonzero
    rw [map_neg, sub_neg_eq_add] at h
    convert h using 2 with l
    exact law_polynomial_eval_compat S j c' l ξ
  have hcs : ∀ l, bounded_dependence_with_constant m (fun t : T => ξ t) (algebraMap S.E Ω (c l)) := by
    intro l
    obtain ⟨H, hH, hb, hz⟩ := hc l
    refine ⟨rename (fun _ : Unit => (none : Option T)) H, fun h => hH ?_, hb.rename _, ?_⟩
    · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
    · rw [aeval_rename]
      have : ((fun o : Option T => o.elim (algebraMap S.E Ω (c l)) fun t : T => ξ t) ∘
          fun _ : Unit => (none : Option T)) = algebraMap S.E Ω ∘ fun _ => c l := rfl
      rw [this, aeval_algebraMap_apply, hz, map_zero]
  have h_alg_indep_6 : (S.const Ω u).compatibility_condition_extension_data_boundedness fun l => algebraMap S.E Ω (c l) := S.G.base_change_map_ideal_hom_spec S.homogeneous _ hu
  obtain ⟨-, b, -, hb, hbs⟩ := number_field_setup.sum_approximation_single S hR hG (hS.mono hgm) hyT hP.2.1 h_alg_indep_6
    (fun l => (hP.2.2.2 l).mono hgm) hcs
  have hr' : S.r + 1 ≤ G^[3] m := hr.trans (hgm.trans (hG.le_iterate_self 3 m))
  have hle : G (G^[3] m) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact hG.lift_iterate_monotone (by norm_num) le_rfl
  have structure_equiv_2 : P.structure_equivalence_under_substitution S.E (P + S.const Ω u) :=
    h_le_smul_symm S (G^[3] m) Ω Ω P o ξ T hr' (hP.mono (hgm.trans (hG.le_iterate_self 3 m))) (Fin (S.r + 1)) ξ T w
      (by simpa using hr') hP.2.2.1 (hgen.mono hle) (P + S.const Ω u) (x + u)
      (fun l => law_polynomial_eval S j c' l) b hη h_val_eq_2 hb hbs hxu
  rw [S.mem_iff_shift]
  intro p hp
  have h := number_field_setup.specialization_equivalence.congruence_add_const S hp u
  rw [const_is_identity] at h
  exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.structure_equivalence_under_substitution.trans structure_equiv_2 h

end valuation_height_bounds_4.derivation_height_main.master_implication_to
