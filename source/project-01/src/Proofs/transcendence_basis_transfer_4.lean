import Proofs.good_valuation_transfer
import Proofs.transcendence_basis_embedding
import Proofs.alg_iso_from_kernel_agreement
import Proofs.diophantine_valuation_transfer
import Proofs.integral_closure_valuation_2
set_option autoImplicit false

noncomputable section
namespace ideal_saturation_main_theorems.B
open MvPolynomial derivation_frame_existence Set IntermediateField
namespace mv_poly_subst_adjoin

theorem commute_with_ring_hom {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → exponential_map_posdef N A) (P) : eval_coeff_hom_ambient_hypotheses_valuation_transfer (span_2 f G) P = f (eval_coeff_hom_ambient_hypotheses_valuation_transfer G P) :=
  DFunLike.congr_fun (ringHom_ext' (RingHom.ext_int _ _) fun u => by simp [eval_coeff_hom_ambient_hypotheses_valuation_transfer, span_2, coeff_map] : eval_coeff_hom_ambient_hypotheses_valuation_transfer (span_2 f G) = f.comp (eval_coeff_hom_ambient_hypotheses_valuation_transfer G)) P

variable (o : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer) {N n d p : ℕ} {K E Ω R R₀ R' J ι : Type} [Field K] [Field E] [Field Ω] [Field R] [Field R₀] [Field R'] [Fintype J]
include o
theorem up {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) {G : J → exponential_map_posdef N A} (h : homogeneous_effective_property n d 0 0 G) : homogeneous_effective_property n d 0 0 (span_2 ψ G) :=
  ((o.gen N A J G).2.2.2 B ψ).2.2.2 n d 0 0 h

theorem gt_from_derivations [CharZero K] [Algebra K Ω] [Algebra K R] [Algebra Ω R'] {j : R →+* R'} (det_valuation : ramification_index_def (algebraMap K Ω) j) (f : derivation_approximation_framework.field_extension_finitely_generated Ω R')
    (h : GT.transcendence_basis_derivation_property K R) : GT.transcendence_basis_derivation_property Ω R' := by
  let _ := ((algebraMap Ω R').comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω R' := .of_algebraMap_eq fun _ => rfl
  exact o.sub K Ω R' R ⟨j, det_valuation.1⟩ h f ⟨fun a => isAlgebraic_algebraMap (⟨a, det_valuation.2.1.ge mem_top⟩ : adjoin Ω (range j))⟩

theorem generic_point_set (sp : Spec) [CharZero E] [IsAlgClosed E] [Algebra E Ω] [Algebra E R₀] [Algebra Ω R'] {j : R₀ →+* R'} (fg : derivation_approximation_framework.field_extension_finitely_generated E R₀)
    (det_valuation : ramification_index_def (algebraMap E Ω) j) {G : J → exponential_map_posdef N Ω} (fg_implies_finite_span : homogeneous_effective_property n d 0 0 G) {x : Fin N → R'} {l : Fin N} (xl : x l = 1)
    (top : adjoin Ω (range x) = ⊤) (on : ∀ i, aeval x (G i) = 0) : ∃ T : Set Ω, T.Finite ∧ ∀ (B : Subalgebra E Ω) (G₀ : J → exponential_map_posdef N B),
      T ⊆ B → span_2 (B.val : B →+* Ω) G₀ = G → ∀ σ : B →ₐ[E] E, ∃ x' : Fin N → R₀,
        homogeneous_effective_property n d 0 0 (span_2 (σ : B →+* E) G₀) ∧ between_geodesic_inequality (span_2 (σ : B →+* E) G₀) x' := by
  obtain ⟨T₁, f1, h1⟩ := sp E Ω R₀ R' j fg det_valuation (Fin N) Unit x (fun _ => univ) fun _ => image_univ.symm ▸ top
  obtain ⟨T₂, f2, h2⟩ := o.prop_finite_descent N n d 0 0 Ω J G fg_implies_finite_span
  refine ⟨T₁ ∪ T₂, f1.union f2, ?_⟩
  rintro B G₀ h rfl σ
  obtain ⟨x', a, b⟩ := h1 B σ (subset_union_left.trans h)
  have e : x' l = 1 := by
    have := b (X l - 1) (by rw [eval₂_sub, eval₂_X, eval₂_one, xl, sub_self])
    rwa [eval₂_sub, eval₂_X, eval₂_one, sub_eq_zero] at this
  refine ⟨x', up o _ (h2 B _ G₀ Subtype.val_injective (fun z m => ⟨⟨z, h (.inr m)⟩, rfl⟩) rfl),
    ((o.gen N E J _).1 R₀ _ x').1.2 ⟨Function.ne_iff.2 ⟨l, e.trans_ne one_ne_zero⟩, fun i => (eval₂_map (σ : B →+* E) x' _ (G₀ i)).trans
      (b _ ((eval₂_map (B.val : B →+* Ω) x _ (G₀ i)).symm.trans (on i)))⟩,
    top_unique ((a ()).ge.trans (adjoin.mono _ _ _ ?_))⟩
  rintro _ ⟨i, -, rfl⟩
  exact ⟨i, l, by rw [e, div_one]⟩

theorem from_avg (e_anticommutation : axiom_structure_exists) (sp : Spec) (height_data_distance : transfer_of_degree_bound) (snd_equivariant_maps_and_constructible_functions_2 : ramification_height) (ci : valuation_bound_with_derivations_ambient_hypotheses_valuation_transfer) (pu : scaled_increment_density) (gc : finite_adjoin_valuation_covering) (group_span_via_action : dual_valuation_transfer_consequence)
    [CharZero K] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra K R] [Algebra Ω R'] [Finite ι] [inst : Algebra ℚ Ω]
    (ld : ∀ (O : ValuationSubring Ω) (y : Ω), Over ℚ O → ∃ (q : ℕ) (z : Fin q → K) (c : Fin q → Ω), (∀ i, z i ≠ 0 ∧ c i ∈ O) ∧
      ∀ D : Derivation ℚ Ω Ω, D y / y = ∑ i, c i * (D (algebraMap K Ω (z i)) / algebraMap K Ω (z i)))
    {y : ι → K} {G : J → exponential_map_posdef N K} {x : Fin N → R} {j : R →+* R'} (top : adjoin ℚ (range y) = ⊤) (fg_implies_finite_span : homogeneous_effective_property n d 0 0 G) (pt : between_geodesic_inequality G x)
    (tr : Algebra.trdeg K R = n) (g : GT.transcendence_basis_derivation_property K R) (det_valuation : ramification_index_def (algebraMap K Ω) j) {τ : Fin p → K} (p0 : 0 < p)
    (ind : AlgebraicIndependent ℚ τ) (rel_iff_char_equiv : generates_over_adjoin_tower n R' (algebraMap K Ω ∘ τ)) (le : min_transcendence_degree_bound n p Ω R') :
    ∃ (m : ℕ) (π : (Fin m → Fin p) → Ω), π ≠ 0 ∧ ∀ O : ValuationSubring Ω, Over ℚ (O.comap (algebraMap K Ω)) →
      integral_condition_over_extension ℚ O {z | (∀ i, y i ∈ O.comap (algebraMap K Ω)) ∧ exists_lift_with_bounded_coeff (N - (n + 1)) (O.comap (algebraMap K Ω)) G →
        (O.comap (algebraMap K Ω)).valuation z = 1} τ π := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  obtain ⟨E, τ', _, hE, tb, h_ring_witness⟩ := orbit_set_is_closed (τ := algebraMap K Ω ∘ τ) (ind.map' (f := IsScalarTower.toAlgHom ℚ K Ω) (algebraMap K Ω).injective)
  obtain ⟨l₀, n0⟩ := Function.ne_iff.1 pt.1.1
  have t1 := det_nonzero_adjoin det_valuation.1 det_valuation.2.1 (factorization_of_derivative.hermitian_norm n0 pt.2)
  have r_component := det_valuation.2.2.trans tr
  obtain ⟨R₀, _, _, j₀, fg, h_combined_tori, -, g₀⟩ := snd_equivariant_maps_and_constructible_functions_2 n p E Ω R' τ' r_component (h_ring_witness.symm ▸ rel_iff_char_equiv)
  obtain ⟨T₁, f1, h1⟩ := generic_point_set o sp fg h_combined_tori (up o (algebraMap K Ω) fg_implies_finite_span) (l := l₀) ((congrArg j (inv_mul_cancel₀ n0)).trans (map_one j)) t1
    fun i => by
      have := congrArg j ((factorization_of_derivative.gl_one_section_exists (fg_implies_finite_span.1 i) (x l₀)⁻¹ x).trans (mul_eq_zero_of_right _ (show aeval x (G i) = 0 from pt.1.2 (G i) (Ideal.subset_span ⟨i, rfl⟩))))
      rw [map_zero, aeval_def, eval₂_comp_left, show j.comp (algebraMap K R) = (algebraMap Ω R').comp (algebraMap K Ω) from
        RingHom.ext det_valuation.1] at this
      exact (eval₂_map (algebraMap K Ω) _ (algebraMap Ω R') (G i)).trans this
  obtain ⟨e⟩ := e_anticommutation N (N - (n + 1)) d J
  obtain ⟨C, pointwise_family_implies_global, c1, c2⟩ := fin_card_le_T G
  obtain ⟨T, hT⟩ : ∃ T : Fin e.t → Set K, ∀ l, T l = {eval_coeff_hom_ambient_hypotheses_valuation_transfer G (e.φ l), (eval_coeff_hom_ambient_hypotheses_valuation_transfer G (e.φ l))⁻¹} ∪ (range y ∪ C) := ⟨_, fun _ => rfl⟩
  have param_power : ∀ l, (T l).Finite := fun l => by
    rw [hT]
    exact (toFinite _).union ((finite_range y).union pointwise_family_implies_global)
  have zero_label : ∀ l, adjoin ℚ (T l) = ⊤ := fun l => top_unique (top.ge.trans (adjoin.mono _ _ _ fun z m => (hT l).ge (.inr (.inl m))))
  obtain ⟨B, spec_inclusion_to_invertible_subalgebra, hB, ⟨σ₀⟩⟩ := ring E (f1.union ((pointwise_family_implies_global.union (finite_iUnion param_power)).image (algebraMap K Ω)))
  choose G₀ hG using fun i => alg_indep_elim (B.val : B →+* Ω) (span_2 (algebraMap K Ω) G i)
    fun α => ⟨⟨_, hB (.inr ⟨_, .inl (c1 i α), rfl⟩)⟩, (coeff_map (algebraMap K Ω) (G i) α).symm⟩
  replace hG : span_2 (B.val : B →+* Ω) G₀ = span_2 (algebraMap K Ω) G := _root_.funext hG
  obtain ⟨s, hs⟩ : ∃ s : ∀ l, T l → B, ∀ l c, (s l c : Ω) = algebraMap K Ω c :=
    ⟨fun l c => ⟨_, hB (.inr ⟨c, .inr (mem_iUnion.2 ⟨l, c.2⟩), rfl⟩)⟩, fun _ _ => rfl⟩
  choose q P A z D hA val_compatibility using fun l => gc ℚ K (T l) (param_power l) (zero_label l)
  choose D' hD using fun l ν b => ((o.derivation_axioms_2 ℚ Ω).2.2 K).1 (D l ν b)
  choose r φ hφ using fun l ν =>
    haveI := lift_fraction_ring (zero_label l) (hA l ν).2.1
    haveI := (param_power l).to_subtype
    pu K Ω p τ E ((congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite (finite_range y))) ind hE (Fin (P l)) (A l ν) (z l ν) (D l ν) (D' l ν) B (T l) (s l) (hA l ν).1 spec_inclusion_to_invertible_subalgebra
      (hA l ν).2.2.1 (fun b => ((hA l ν).2.2.2 b).2.2) (hD l ν) fun c => ⟨c, (hA l ν).2.1 c.2, (hs l c).symm⟩
  choose x' hx using h1 B G₀ (subset_union_left.trans hB) hG
  obtain ⟨σ, hσ⟩ : ∃ σ : Option (Σ l ν, Fin (r l ν)) → B →ₐ[E] E, ∀ l ν h, σ (some ⟨l, ν, h⟩) = φ l ν h :=
    ⟨fun a => a.elim σ₀ fun u => φ u.1 u.2.1 u.2.2, fun _ _ _ => rfl⟩
  obtain ⟨m, π, pi_ne_zero_3, core⟩ := ci N n d p E Ω R₀ J _ τ' (fun h => span_2 (σ h : B →+* E) G₀) (fun h => x' (σ h)) p0 (transcendence_basis_cardinality_invariance _ _ tb)
    (h_combined_tori.2.2.symm.trans r_component) (g₀ (gt_from_derivations o det_valuation ((congrArg IntermediateField.FG t1).mp (fg_adjoin_of_finite (finite_range _))) g)) ((height_data_distance E Ω R₀ R' j₀ fg h_combined_tori n p).1.2 le)
    fun h => hx (σ h)
  have e1 : ∀ a, algebraMap E Ω (τ' a) = algebraMap K Ω (τ a) := congrFun h_ring_witness
  have e2 : ∀ i, algebraMap E Ω (one_2 τ' i) = algebraMap K Ω (one_2 τ i) := fun i => by
    rw [← valuation_derivation_decomposition.algebra_map_commutes_with, ← valuation_derivation_decomposition.algebra_map_commutes_with]
    exact congrArg (one_2 · i) h_ring_witness
  simp only [e1, e2] at core
  have fiber_over_set : ∀ O : ValuationSubring Ω, Over ℚ (O.comap (algebraMap K Ω)) → Over ℚ O := fun O h a => by
    rw [IsScalarTower.algebraMap_apply ℚ K Ω]
    exact h a
  refine ⟨m, π, pi_ne_zero_3, fun O hO => ?_⟩
  by_cases h : (∀ i, y i ∈ O.comap (algebraMap K Ω)) ∧ exists_lift_with_bounded_coeff (N - (n + 1)) (O.comap (algebraMap K Ω)) G
  · obtain ⟨nat_index_eq, l, pair_two_eq_add⟩ := (e.good K _ G fg_implies_finite_span.1).1 h.2
    obtain ⟨pair_two_eq_add, pair_three_eq_mul, pair_four_eq_neg⟩ := completion_lipschitz_norm_bounds.valuation_one_iff_unit.1 pair_two_eq_add
    obtain ⟨ν, hν⟩ := val_compatibility l _ hO ((hT l).le.trans (union_subset (pair_subset pair_three_eq_mul pair_four_eq_neg) (union_subset (range_subset_iff.2 h.1) (c2 _ nat_index_eq))))
    obtain ⟨-, -, a1, a2⟩ := hA l ν
    refine group_span_via_action K Ω p m _ O _ τ π _ _ ind a1 (fun i => ⟨fun _ => completion_lipschitz_norm_bounds.valuation_one_iff_unit.2 ⟨a1.tb.1.ne_zero i, hν (a2 i).1, hν (a2 i).2.1⟩, hν (a2 i).1⟩)
      fun i I => hφ l ν _ (fun O₂ u box_power box_scalar_multiple => ?_) O (image_subset_iff.2 hν)
    have cf : ∀ i α, ∃ c, algebraMap E Ω ((span_2 (φ l ν u : B →+* E) G₀ i).coeff α) = (φ l ν u (s l c) : Ω) := fun i α =>
      ⟨⟨_, (hT l).ge (.inr (.inr (c1 i α)))⟩, congrArg Subtype.val ((coeff_map (φ l ν u : B →+* E) (G₀ i) α).trans (congrArg (φ l ν u) (Subtype.ext
        ((((coeff_map (B.val : B →+* Ω) (G₀ i) α).symm.trans (congrArg (fun H : J → exponential_map_posdef N Ω => (H i).coeff α) hG)).trans
          (coeff_map (algebraMap K Ω) (G i) α)).trans (hs l ⟨_, (hT l).ge (.inr (.inr (c1 i α)))⟩).symm))))⟩
    have := (core O₂ (fiber_over_set O₂ fun a => box_power ⟨_, (A l ν).algebraMap_mem a, rfl⟩)).2 (some ⟨l, ν, u⟩) (fun t => D' l ν (I t))
    rw [hσ] at this
    simp only [hD] at this
    refine this ((e.good Ω O₂ (span_2 (algebraMap E Ω) (span_2 (φ l ν u : B →+* E) G₀)) fun i => ((hx _).1.1 i).map _).2 ⟨fun i α => (cf i α).elim fun c w => ?_, l, ?_⟩)
      (fun t i α => (cf i α).elim fun c w => by rw [w]; exact (box_scalar_multiple c).2 (I t)) i
    · exact mem_of_eq_of_mem ((coeff_map (algebraMap E Ω) _ α).trans w) (show _ ∈ (O₂ : Set Ω) from (box_scalar_multiple c).1)
    obtain ⟨c, c', d1, d2⟩ : ∃ c c' : T l, c.1 = eval_coeff_hom_ambient_hypotheses_valuation_transfer G (e.φ l) ∧ c'.1 = (eval_coeff_hom_ambient_hypotheses_valuation_transfer G (e.φ l))⁻¹ :=
      ⟨⟨_, (hT l).ge (.inl (.inl rfl))⟩, ⟨_, (hT l).ge (.inl (.inr rfl))⟩, rfl, rfl⟩
    have period_matrix_col0 : eval_coeff_hom_ambient_hypotheses_valuation_transfer G₀ (e.φ l) = s l c := Subtype.ext (by
      rw [hs, d1, ← commute_with_ring_hom, ← hG, commute_with_ring_hom]
      rfl)
    have period_matrix_col1 : s l c * s l c' = 1 := Subtype.ext (by
      rw [Subalgebra.coe_mul, hs, hs, d1, d2, ← map_mul, mul_inv_cancel₀ pair_two_eq_add, map_one]
      rfl)
    have third_moment_residual : (φ l ν u (s l c) : Ω) * φ l ν u (s l c') = 1 :=
      congrArg Subtype.val ((map_mul (φ l ν u) _ _).symm.trans ((congrArg (φ l ν u) period_matrix_col1).trans (map_one (φ l ν u))))
    rw [commute_with_ring_hom, commute_with_ring_hom, period_matrix_col0]
    exact completion_lipschitz_norm_bounds.valuation_one_iff_unit.2 ⟨left_ne_zero_of_mul_eq_one third_moment_residual, (box_scalar_multiple c).1,
      mem_of_eq_of_mem (inv_eq_of_mul_eq_one_right third_moment_residual) (show _ ∈ (O₂ : Set Ω) from (box_scalar_multiple c').1)⟩
  · obtain ⟨⟨v, M, M', v1, v2, v3⟩, -⟩ := core O (fiber_over_set O hO)
    choose q' z c c1 matrix_divisibility_implies_subspace_preservation using fun b => ld O (v b) (fiber_over_set O hO)
    refine diophantine_approximation_property_2.diophantine_transfer (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M M'
      (fun x => ⟨(c1 x.1 x.2).1, fun u => absurd u h⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (matrix_divisibility_implies_subspace_preservation b D)).trans (valuation_derivation_decomposition.sum_decompose_sigma c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1 v3
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O.zero_mem
end mv_poly_subst_adjoin

theorem main_theorem_implication_chain_ambient_hypotheses_valuation_transfer : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → axiom_structure_exists → Spec → transfer_of_degree_bound → ramification_height → ratio_bounded_by_infimum → valuation_bound_with_derivations_ambient_hypotheses_valuation_transfer → scaled_increment_density → finite_adjoin_valuation_covering → dual_valuation_transfer_consequence → transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer := by
  intro o e_anticommutation sp height_data_distance snd_equivariant_maps_and_constructible_functions_2 equiv_fin_to_finsupp ci pu gc group_span_via_action N n d K R R' J ι _ _ _ _ _ _ _ _ y G x j top fg_implies_finite_span pt tr ge g det_valuation
  obtain ⟨p, τ, ind, rel_iff_char_equiv, le⟩ := equiv_fin_to_finsupp n K R R' j (factorization_of_derivative.FG_preserved_under_equiv pt.2) ge tr det_valuation
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, fun _ => 1, ind, fun z => one_ne_zero (congrFun z Fin.elim0), rel_iff_char_equiv, fun O _ =>
      ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0, fun _ a => a.elim0, fun i I => ?_⟩⟩
    have e : one_2 τ i = 1 := Fin.cases (motive := fun i => one_2 τ i = 1) rfl (fun a => a.elim0) i
    rw [e, one_mul]
    unfold rel_prod_x
    exact sum_mem fun _ _ => mul_mem O.one_mem (prod_mem fun t _ => t.elim0)
  obtain ⟨m, π, pi_ne_zero_3, h⟩ := mv_poly_subst_adjoin.from_avg o e_anticommutation sp height_data_distance snd_equivariant_maps_and_constructible_functions_2 ci pu gc group_span_via_action (inst := AlgebraicClosure.instAlgebra K) (o.log_deriv_decomp ℚ K)
    top fg_implies_finite_span pt tr g det_valuation p0 ind rel_iff_char_equiv le
  obtain ⟨r, f, pair_zero_eq_eq, hn⟩ := o.valuation_descent ℚ K p m τ π pi_ne_zero_3
  refine ⟨p, r, τ, f, ind, pair_zero_eq_eq, rel_iff_char_equiv, fun O fiber_over_set => hn O _ ?_⟩
  rintro O' rfl
  exact h O' fiber_over_set

end ideal_saturation_main_theorems.B
