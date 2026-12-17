import Proofs.galois_valuation_result
import Proofs.finite_data_normal_subgroup

set_option autoImplicit false
set_option pp.maxSteps 30
noncomputable section
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.general_block_matrix
open almost_complex_lattice_automorphic.number_theoretic_transfer.local_ring_discriminant Filter Topology
section
variable {C : Type} [NormedField C] [IsUltrametricDist C] (K : Subfield C) {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] C]
  (hj : ∀ c, algebraMap ℚ_[p] C c ∈ K)
def constructor_2 : full_setup_structure p where
  Λ := C
  G := height_growth_structure K
  a := ⟨⟨fun g => AlgEquiv.ofRingEquiv (f := g.1) fun c => g.2.2 _ (hj c), rfl⟩, fun _ _ => rfl⟩
  χ := prod_pow_units K p
  𝒪 := growth_bound_structure K
theorem existence_of_torsion_free_subalgebra [IsAlgClosed C] [CharZero C] (odd : 2 < p) (lt : ‖(p : C)‖ < 1) (W : Subring C) (hW : ∀ a ∈ W, a ∈ K ∧ ‖a‖ ≤ 1)
    (hK : ∀ a ∈ K, ‖a‖ < 1 → ‖a‖ ≤ ‖(p : C)‖) (res : ∀ a : C, ‖a‖ ≤ 1 → ∃ b ∈ K, ‖a - b‖ < 1)
    (den : ∀ (a : C) (ε : ℝ), 0 < ε → ∃ b, IsAlgebraic K b ∧ ‖a - b‖ < ε)
    (g1 : ∀ σ : C ≃+* C, (∀ a ∈ K, σ a = a) → ∃ τ : height_growth_structure K, ∀ a, IsAlgebraic K a → τ.1 a = σ a)
    (g2 : ∀ z : ℤ_[p]ˣ, ∃ g : height_growth_structure K, ∀ (i : ℕ) (ζ : C), ζ ^ p ^ i = 1 → g.1 ζ = ζ ^ z.1.appr i)
    (eta2_over_eta3_cubed : ∀ (j : ℕ) (ζ : C), ζ ^ p ^ j = 1 → ∀ x ∈ Subfield.closure (insert ζ K), ‖x‖ ≤ 1 → x ∈ Subring.closure (insert ζ W)) :
    ∃ (ζ : ℕ → C) (A : Subalgebra ℚ_[p] C), (constructor_2 K hj).hypotheses_structure_linearization_hypotheses ζ A ∧ ∀ x : C, x ∈ A → IsAlgebraic K x := by
  obtain ⟨ζ, hζ⟩ := sub_fin_succ C p
  have preserves_mem : ∀ a ∈ K, a ∈ algebraicClosure K C := fun a h => IntermediateField.algebraMap_mem _ (⟨a, h⟩ : K)
  let A : Subalgebra ℚ_[p] C := ⟨(algebraicClosure K C).toSubsemiring, fun c => preserves_mem _ (hj c)⟩
  have admissible_from_relation : ∀ x : C, x ∈ A ↔ IsAlgebraic K x := fun _ => mem_algebraicClosure_iff
  have bounded_of_succ : Dense (A : Set C) := Metric.dense_iff.2 fun a ε e => (den a ε e).imp fun b h =>
    ⟨mem_ball_iff_norm'.2 h.2, (admissible_from_relation b).2 h.1⟩
  have submatrix_2 : ∀ y ∈ A, (∀ g : height_growth_structure K, g.1 y ∈ A) ∧ ∃ N ∈ growth_bound_structure K, ∀ g ∈ N, g.1 y = y := fun y hy =>
    ⟨fun g => (admissible_from_relation _).2 (((admissible_from_relation y).1 hy).algHom (height_growth_structure.integrality_transfer_through_injective_map g).toAlgHom), (eigenvalue_polynomial_lift {y} fun a ha => by
      rw [Finset.mem_singleton.1 ha]; exact (admissible_from_relation y).1 hy).imp fun N n => ⟨n.1, fun g hg => n.2 g hg y (Finset.mem_singleton_self _)⟩⟩
  refine ⟨ζ, A, ⟨odd, fun g => g.2.1, fun N h => ?_, arbitrarily_close_to_one_in_family, ⟨bounded_of_succ, submatrix_2⟩,
    fun N h => ext_galois_basis lt (fun a ha => ⟨hK a ha, fun a1 => ?_⟩)
      (fun σ s a ha => (g1 σ s).elim fun τ t => (congrArg norm (t a ha)).symm.trans (τ.2.1 a)) h,
    ⟨IsPrimitiveRoot.one_right_iff.1 (hζ 0).1, ?_, fun j => ⟨(hζ j).2, ((hζ j).1.isOfFinOrder (pow_pos hp.1.pos j).ne').norm_eq_one.le,
      fun g => action_on_roots_of_unity_via_appr g j _ (hζ j).1.pow_eq_one⟩⟩, fun x hx fx x1 => ?_⟩, fun x => (admissible_from_relation x).1⟩
  · obtain ⟨n1, shift_two, degree_triple⟩ := normal_finite_index_closed_under_meet h
    exact ⟨n1, shift_two, degree_triple, @surjective_char_open_image_near_one p _ _ _ (prod_pow_units K p) (fun z => (g2 z).imp fun g e => wt_dot_g_diff g z e) N n1 shift_two⟩
  · obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.1.pos
    have t1 : ‖t‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 ((norm_pow t p).symm.trans_le a1)
    obtain ⟨b, index_three, bound_iterated⟩ := res t t1
    have k_leq_R_bound : ‖b‖ ≤ 1 := by rw [← sub_sub_cancel t b]; exact tag_submodule_bounded_by_filtration t1 bound_iterated.le
    refine ⟨b, index_three, lt_of_le_of_lt ?_ bound_iterated⟩
    simpa using loc_product_form_transfer (Finset.range p) (fun _ => t) (norm_nonneg _) k_leq_R_bound fun _ => ⟨t1, le_rfl⟩
  · have := (hζ 1).1
    rw [pow_one] at this
    exact this.geom_sum_eq_zero hp.1.one_lt
  · obtain ⟨j, e⟩ := fixed_element_in_subfield_closure g1 (fun j => (hζ j).1) ((admissible_from_relation x).1 hx) fx
    refine AddSubgroup.closure_mono ?_ (subring_closure_in_addspan_powers W _ (eta2_over_eta3_cubed j _ (hζ j).1.pow_eq_one x e x1))
    rintro _ ⟨c, c1, i, rfl⟩
    exact ⟨c, preserves_mem c (hW c c1).1, j, i, fun g _ => g.2.2 c (hW c c1).1, (hW c c1).2.trans (Nat.one_le_cast.2 hp.1.pos), rfl⟩
end

def auxiliary_structure_parametric_polynomial_construction_3 {p : ℕ} [Fact p.Prime] (_ : p_adic_galois_framework.p_adic_field_data p) : Type := ℂ
section
variable {p : ℕ} [Fact p.Prime] (u : p_adic_galois_framework.p_adic_field_data p)
instance : NormedField (auxiliary_structure_parametric_polynomial_construction_3 u) := u.v.ν.toNormedField
instance : IsUltrametricDist (auxiliary_structure_parametric_polynomial_construction_3 u) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm u.v.le_add_dup
instance : IsAlgClosed (auxiliary_structure_parametric_polynomial_construction_3 u) := Complex.isAlgClosed
instance : CharZero (auxiliary_structure_parametric_polynomial_construction_3 u) := inferInstanceAs (CharZero ℂ)
instance : NormedAlgebra ℚ_[p] (auxiliary_structure_parametric_polynomial_construction_3 u) := { RingHom.toAlgebra (S := auxiliary_structure_parametric_polynomial_construction_3 u) u.j with
  norm_smul_le := fun c x => ((map_mul u.v.ν (u.j c) x).trans (congrArg (· * u.v.ν x) (u.hj c).2)).le }
instance : CompleteSpace (auxiliary_structure_parametric_polynomial_construction_3 u) := Metric.complete_of_cauchySeq_tendsto fun x hx =>
  (u.exists_compl_x x (((cauchySeq_iff_tendsto_dist_atTop_0.1 hx).comp (((tendsto_add_atTop_nat 1).prod_atTop tendsto_id).comp
    tendsto_atTop_diagonal)).congr fun i => dist_eq_norm (x (i + 1)) (x i))).imp fun _ h => tendsto_iff_norm_sub_tendsto_zero.2 h.1
end

theorem pair_action_identity : bounded_set_finiteness := fun p _ u odd => by
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := p_adic_main_theorem p u
  obtain ⟨ζ, A, a, b⟩ := existence_of_torsion_free_subalgebra (C := auxiliary_structure_parametric_polynomial_construction_3 u) u.K (fun c => (u.hj c).1) odd (unit_p_adic_valuation_lt_one u) u.W (fun a => (u.hW a).1)
    (fun a ha h => (u.div_p_in_V.1 a ha h).trans_eq u.v.hp.2.symm) u.div_p_in_V.2 u.den
    (fun σ h => (g1 σ h).elim fun τ t => ⟨⟨τ, t.1.1, t.1.2.1⟩, t.2⟩) (fun z => (g2 z).elim fun τ t => ⟨⟨τ, t.1.1, t.1.2.1⟩, t.2⟩)
    fun j ζ e => (eta2_over_eta3_cubed j ζ e).1
  exact ⟨constructor_2 (C := auxiliary_structure_parametric_polynomial_construction_3 u) u.K fun c => (u.hj c).1, RingEquiv.refl ℂ, (height_growth_structure (C := auxiliary_structure_parametric_polynomial_construction_3 u) u.K).subtype, ζ, A,
    ⟨⟨inferInstanceAs (CompleteSpace (auxiliary_structure_parametric_polynomial_construction_3 u)), fun _ => rfl, fun _ => rfl⟩, ⟨Subtype.val_injective, Set.ext fun σ =>
      ⟨fun ⟨g, e⟩ => e ▸ ⟨g.2.1, g.2.2, fun _ e => (Finset.notMem_empty _ e).elim⟩, fun h => ⟨⟨σ, h.1, h.2.1⟩, rfl⟩⟩,
      fun g => ⟨action_on_roots_of_unity_via_appr (C := auxiliary_structure_parametric_polynomial_construction_3 u) g, fun _ => rfl⟩⟩,
      fun N ⟨c, c1, _, abs_le_one_cases⟩ => ⟨c, c1, fun g => (abs_le_one_cases g).trans ⟨fun h => ⟨g.2.1, g.2.2, h⟩, fun h => h.2.2⟩⟩,
      fun c c1 => (eigenvalue_polynomial_lift (C := auxiliary_structure_parametric_polynomial_construction_3 u) c c1).imp fun N n => ⟨n.1, fun g hg => ⟨g.2.1, g.2.2, n.2 g hg⟩⟩⟩, a, b⟩
theorem property_holds_for_all_S : radius_bound_implication := fun _ _ => pair_action_identity

end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.general_block_matrix
