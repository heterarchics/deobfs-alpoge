import Proofs.finite_quotient_adjoin
import Proofs.alg_hom_count_graded_section
import Proofs.derivation_presentation_structure
import Proofs.geometric_height_conjecture
import Proofs.hahn_series_homomorphism_2

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open height_bound_conjectures_2 CategoryTheory AlgebraicGeometry Module NumberField
open scoped LaurentSeries

variable {F : Type} [Field F]

theorem unit_ratio_is_in_image {K : Type} [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) (a : valuation_adjoin_subalgebra j) : ∃ f, j f = a.1 := by
  have : valuation_adjoin_subalgebra j ≤ j.range := Algebra.adjoin_le (by
    rintro _ ⟨f, -, rfl⟩
    exact ⟨f, rfl⟩)
  exact this a.2

theorem valuation_lt_one_and_inverse_in_subring_implies_zero {K : Type} [Field K] (W : ValuationSubring K) {f : K} (h : f⁻¹ ∈ W) (h1 : W.valuation f < 1) :
    f = 0 := by
  by_contra hf
  have h7 := map_mul W.valuation f f⁻¹
  rw [mul_inv_cancel₀ hf, map_one] at h7
  exact absurd (h7.trans_le (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 h))) (not_le.2 h1)

section
variable (hG : derivation_interpolation_data.main_structure) {C : smooth_proper_integral_curve F}
include hG

theorem singleton_is_closed {y : C.X} {f : C.field} (hf : f ≠ 0) (h : integral_element_at_point y f) : IsClosed {y} := by
  obtain ⟨-, e, he⟩ := hG.valuation_local_props F C
  obtain ⟨h1, h2, -⟩ := hG.chi_norm_sq_vanishes F C y _ (he y).1
  exact h2.2 fun ht => hf (valuation_lt_one_and_inverse_in_subring_implies_zero _ (by rw [ht]; trivial) ((h1 f).1 h))

theorem eval_neg_coeff_zero {y : C.X} {f : C.field} {c : F} (h : integral_element_at_point y (f - algebraMap F _ c)) :
    integral_element_at_point y f ↔ c = 0 := by
  refine ⟨fun hf => ?_, fun hc => by simpa [hc] using h⟩
  obtain ⟨-, e, he⟩ := hG.valuation_local_props F C
  obtain ⟨h1, -⟩ := hG.chi_norm_sq_vanishes F C y _ (he y).1
  have h2 := Valuation.map_sub_lt _ ((h1 _).1 hf) ((h1 _).1 h)
  rw [sub_sub_cancel] at h2
  exact (map_eq_zero _).1 (valuation_lt_one_and_inverse_in_subring_implies_zero _ (by rw [← map_inv₀]; exact (e y).2 _) h2)

variable [PerfectField F]

theorem mk_val_x {x : C.pointed_stalk_hom} {j} (hj : place_order_condition x j) {z : C.X} (h h') : ∃ J, (Pair.mk C x {z} h h').ideal_membership_via_integrality j J ∧
    J ≠ ⊥ ∧ J.IsRadical ∧ Module.Finite F (valuation_adjoin_subalgebra j ⧸ J) ∧ 0 < finrank F (valuation_adjoin_subalgebra j ⧸ J) ∧
      0 < C.hom.residueDegree z := by
  obtain ⟨hA, J, left_kernel_of_one_minus_eps, h0, hr, hd⟩ := hG.pair_existence_statement_theorem F (Pair.mk C x {z} h h') j hj
  have := resolution_approximation_system.divisor_data.quotient_finite_dim_over_base hG.cells F _ _ J hA h0
  have kernel_nonzero : J ≠ ⊤ := fun ht => by
    have h1 := (left_kernel_of_one_minus_eps 1 1 (map_one j)).1 (by rw [ht]; trivial) z (Finset.mem_singleton_self z)
    refine one_ne_zero ((eval_neg_coeff_zero hG (c := 1) ?_).1 h1)
    exact ⟨0, zero_mem _, by simp⟩
  have := Ideal.Quotient.nontrivial_iff.2 kernel_nonzero
  have hp : 0 < finrank F (valuation_adjoin_subalgebra j ⧸ J) := finrank_pos
  exact ⟨J, left_kernel_of_one_minus_eps, h0, hr, inferInstance, hp, hp.trans_eq (hd.trans (Finset.sum_singleton _ _))⟩

theorem membership_in_delta {P : Pair F} {j I} (hj : place_order_condition P.x j) (hI : P.ideal_membership_via_integrality j I) {z : P.C.X}
    (hz : z ≠ P.x.sequence_term) (h : ∀ f (a : valuation_adjoin_subalgebra j), j f = a.1 → a ∈ I → integral_element_at_point z f) : z ∈ P.Δ := by
  by_contra hn
  obtain ⟨-, I', hI', h0, -, hd⟩ := hG.pair_existence_statement_theorem F P j hj
  obtain rfl : I = I' := Ideal.ext fun a => by
    obtain ⟨f, hf⟩ := unit_ratio_is_in_image j a
    rw [hI f a hf, hI' f a hf]
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f, hf⟩ := unit_ratio_is_in_image j a
  have hc : IsClosed {z} := singleton_is_closed hG (fun e => ha0 (Subtype.ext (by simpa [e] using hf.symm))) (h f a hf ha)
  obtain ⟨-, J, left_kernel_of_one_minus_eps, -, -, hd'⟩ := hG.pair_existence_statement_theorem F ⟨P.C, P.x, P.Δ.cons z hn, by
    simpa using ⟨hc, P.closed⟩, by simpa using ⟨hz.symm, P.off⟩⟩ j hj
  obtain rfl : I = J := Ideal.ext fun a => by
    obtain ⟨f, hf⟩ := unit_ratio_is_in_image j a
    rw [left_kernel_of_one_minus_eps f a hf]
    exact ⟨fun ha => (Finset.forall_mem_cons hn _).2 ⟨h f a hf ha, (hI f a hf).1 ha⟩,
      fun frame_derivative_formula => (hI f a hf).2 fun y hy => frame_derivative_formula y (Finset.mem_cons_of_mem (hb := hn) hy)⟩
  obtain ⟨-, -, -, -, -, -, hp⟩ := mk_val_x hG hj (z := z) (by simpa using hc) (by simpa using hz.symm)
  have : P.frame_degree = P.C.hom.residueDegree z + P.frame_degree := hd.symm.trans (hd'.trans (Finset.sum_cons hn))
  omega

end

variable {E : Type} [Field E] [Algebra F E] {P : Pair F} {C' : smooth_proper_integral_curve E} {p : C'.X ⟶ P.C.X} {x' : C'.pointed_stalk_hom}
  {j : P.C.field →ₐ[F] F⸨X⸩} {I : Ideal (valuation_adjoin_subalgebra j)}

variable (p x' j) in
structure Lift (i : P.C.field →+* C'.field) (j' : C'.field →ₐ[E] E⸨X⸩) : Prop where
  above : place_order_condition x' j'
  ring : valuation_adjoin_subalgebra j' = cast_succ_2 (valuation_adjoin_subalgebra j) E
  map : ∀ f, j' (i f) = (j f).map (algebraMap F E)
  chi_norm_sq_vanishes : ∀ y f, integral_element_at_point y (i f) ↔ integral_element_at_point (p y) f
  fibre : ∀ y, p y = P.x.sequence_term ↔ y = x'.sequence_term

theorem Lift.lift_ring_compat {i j'} (L : Lift p x' j i j') {f} {a : valuation_adjoin_subalgebra j} (h : j f = a.1) :
    j' (i f) = (up L.ring a).1 := by rw [L.map, up_component_formula, h]

section
variable [NumberField F] [NumberField E] (hG : derivation_interpolation_data.main_structure)
include hG

omit [NumberField E] in
theorem Lift.mem_R_iff_zero {i j'} (L : Lift p x' j i j') (hj : place_order_condition P.x j) (hI : P.ideal_membership_via_integrality j I) {w : C'.X}
    (hw : w ≠ x'.sequence_term) : p w ∈ P.Δ ↔ ∀ f (a : valuation_adjoin_subalgebra j), j f = a.1 → a ∈ I → integral_element_at_point w (i f) :=
  ⟨fun h f a hf ha => (L.chi_norm_sq_vanishes w f).2 ((hI f a hf).1 ha _ h),
    fun h => membership_in_delta hG hj hI (mt (L.fibre w).1 hw) fun f a hf ha => (L.chi_norm_sq_vanishes w f).1 (h f a hf ha)⟩

variable (hE : valuation_order_extension_property)
include hE

theorem local_ring_lift (hp : scheme_pullback_condition p) (hx : p x'.sequence_term = P.x.sequence_term) (hj : place_order_condition P.x j) :
    ∃ i j', Lift p x' j i j' := by
  have : Module.Finite F E := .of_restrictScalars_finite ℚ F E
  obtain ⟨i, h_i_2, top_d, h_top_d⟩ := hG.field_morphism_lift F E P.C C' p hp
  let _ : Algebra P.C.field C'.field := i.toAlgebra
  let _ : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E C'.field := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F P.C.field C'.field := .of_algebraMap_eq fun a => (h_i_2 a).symm
  obtain ⟨-, e, he⟩ := hG.valuation_local_props E C'
  obtain ⟨j', h1, h2, h3⟩ := hE F P.C.field E C'.field (hG.words' F P.C).1 inferInstance top_d j hj.1
  have h4 : ∀ y, p y = P.x.sequence_term → ∀ f, f ∈ (e y).1 ↔ 0 ≤ (j' f).order := fun y hy => h3 _ fun f => by
    change i f ∈ (e y).1.toSubring ↔ _
    rw [(he y).1, (h_top_d y f).1, hy, hj.2]
  refine ⟨i, j', ⟨?_, fun f => ?_⟩, h2, h1, fun y f => (h_top_d y f).2, fun y => ⟨fun hy => ?_, fun hy => hy ▸ hx⟩⟩
  · obtain ⟨t, ht⟩ := hj.1
    exact ⟨algebraMap _ _ t, by rw [h1, (laurent_series_order_preserved _ _).1, ht]⟩
  · rw [← h4 _ hx, ← (he x'.sequence_term).1]
    exact Iff.rfl
  · refine e.injective (Subtype.ext (SetLike.ext fun f => ?_))
    rw [h4 y hy, h4 _ hx]

theorem injective_lift_with_vanishing {n : ℕ} (σ : P.matrix_split_data E n) (hj : place_order_condition P.x j) (hI : P.ideal_membership_via_integrality j I) :
    ∃ (i : _) (j' : _) (L : Lift σ.p σ.x j i j') (χ : Fin n → valuation_adjoin_subalgebra j' →ₐ[E] E), Function.Injective χ ∧
      (∀ k, is_homogeneous_value j' (σ.y k) (χ k)) ∧ ∀ k, ∀ a ∈ I, χ k (up L.ring a) = 0 := by
  obtain ⟨i, j', L⟩ := local_ring_lift hG hE σ.change σ.point hj
  obtain ⟨e, he⟩ := hG.values E σ.C σ.x j' L.above
  have hm : ∀ k, σ.p (σ.y k).sequence_term ∈ P.Δ := fun k => σ.divisor.ge ⟨k, rfl⟩
  have hy : ∀ k, σ.y k ≠ σ.x := fun k h => P.off (by rw [← σ.point, ← h]; exact hm k)
  have frame_derivative_formula : ∀ k, is_homogeneous_value j' (σ.y k) (e ⟨_, hy k⟩) := fun k => (he ⟨_, hy k⟩ _).2 rfl
  refine ⟨i, j', L, fun k => e ⟨_, hy k⟩, fun k l h => σ.injective (congrArg Subtype.val (e.injective h)), frame_derivative_formula,
    fun k a ha => ?_⟩
  obtain ⟨f, hf⟩ := unit_ratio_is_in_image j a
  exact (eval_neg_coeff_zero hG (frame_derivative_formula k _ _ (L.lift_ring_compat hf))).1 ((L.chi_norm_sq_vanishes _ f).2 ((hI f a hf).1 ha _ (hm k)))

end

theorem pair_extension_existence_under_hypotheses (hG : derivation_interpolation_data.main_structure) (hE : valuation_order_extension_property) : pair_extension_existence := by
  intro F _ _ P E _ _ _
  obtain ⟨j, hj⟩ := (hG.valuation_subring_coatom_2 F P.C).1 P.x
  obtain ⟨hA, I, hI, h0, hr, hd⟩ := hG.pair_existence_statement_theorem F P j hj
  have hfin := resolution_approximation_system.divisor_data.quotient_finite_dim_over_base hG.cells F _ _ I hA h0
  obtain ⟨K, _, _, _, h_iso_2, -, -, h_partition_cover, hk₀, -⟩ := resolution_approximation_system.divisor_data.graded_section_existence_via_main_theorem F _ I hr hfin
  obtain ⟨M, _, _, _, _, _, _, _⟩ := differential_operator_structure.number_field_compositum.number_field_compositum_exists F E K
  obtain ⟨ψ, hψ, hk⟩ : ∃ ψ : Fin (finrank F (valuation_adjoin_subalgebra j ⧸ I)) → valuation_adjoin_subalgebra j →ₐ[F] M, Function.Injective ψ ∧
      ∀ k, ∀ a ∈ I, ψ k a = 0 := ⟨_, (composition_with_scalar_tower_injective M).comp h_partition_cover, fun k a ha => by simp [hk₀ k a ha]⟩
  obtain ⟨a₀, ha₀, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f₀, hf₀⟩ := unit_ratio_is_in_image j a₀
  have rational_in_zmultiples_implies_zero : f₀ ≠ 0 := fun e => ha0 (Subtype.ext (by simpa [e] using hf₀.symm))
  rw [← hd]
  refine ⟨fun n σ => ?_, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  · obtain ⟨i, j', L, χ, hχ, frame_derivative_formula, hz⟩ := injective_lift_with_vanishing hG hE σ hj hI
    refine le_antisymm (by simpa using char_poly_eval_bound (I := I) ((restrict_scalars_injective L.ring).comp hχ) hz) ?_
    have : ∀ k, ∃ l, ψ k = val_tendsto_inf L.ring ((Algebra.ofId E M).comp (χ l)) := fun k => by
      obtain ⟨θ, hθ⟩ := graded_map_surjective hA.2.1 L.ring (ψ k)
      have left_kernel_of_one_minus_eps : ∀ a ∈ I, up L.ring a ∈ RingHom.ker θ := fun a ha => by
        rw [RingHom.mem_ker, ← restrict_scalars_apply, hθ, hk k a ha]
      have hpr : (RingHom.ker θ).IsPrime := RingHom.ker_isPrime θ
      obtain ⟨Δ, h, h', hΔ⟩ := hG.pair_construction_statement_theorem E σ.C σ.x j' (RingHom.ker θ) L.above (fun e => rational_in_zmultiples_implies_zero (by
        have h1 := left_kernel_of_one_minus_eps a₀ ha₀
        rw [e, Ideal.mem_bot] at h1
        simpa [h1] using L.lift_ring_compat hf₀)) hpr.isRadical
      obtain ⟨l, -, hl⟩ := (hpr.inf_le' (s := Finset.univ) (f := fun l => RingHom.ker (χ l))).1 fun b hb => by
        obtain ⟨f, hf⟩ := unit_ratio_is_in_image j' b
        refine (hΔ f b hf).2 fun w hw => ?_
        obtain ⟨l, rfl⟩ := σ.divisor.le ((L.mem_R_iff_zero hG hj hI fun e : w = _ => h' (e ▸ hw)).2 fun g a hg ha =>
          (hΔ _ _ (L.lift_ring_compat hg)).1 (left_kernel_of_one_minus_eps a ha) w hw)
        exact (eval_neg_coeff_zero hG (frame_derivative_formula l f b hf)).2 (Finset.inf_le (f := fun l => RingHom.ker (χ l)) (Finset.mem_univ l) hb)
      refine ⟨l, hθ ▸ congrArg _ (AlgHom.ext fun b => ?_)⟩
      have h2 : θ (b - algebraMap E _ (χ l b)) = 0 := hl (by simp [RingHom.mem_ker])
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h2
      exact h2
    choose l hl using this
    simpa using Fintype.card_le_of_injective l fun k k' e => hψ (by rw [hl, hl, e])
  have : Module.Finite F M := .of_restrictScalars_finite ℚ F M
  obtain ⟨⟨C', p, hp⟩, hC⟩ := hG.base_change_compatibility_condition_holds F M P.C
  obtain ⟨-, e₀, he₀, -⟩ := hC C' p hp
  have hx : p (e₀ P.x).sequence_term = P.x.sequence_term := (he₀ P.x).ge rfl
  obtain ⟨i, j', L⟩ := local_ring_lift hG hE hp hx hj
  obtain ⟨e, he⟩ := hG.values M C' _ j' L.above
  choose χ hχ using fun k => graded_map_surjective hA.2.1 L.ring (ψ k)
  have frame_derivative_formula : ∀ k, is_homogeneous_value j' (e.symm (χ k)).1 (χ k) := fun k => (he _ _).2 (e.apply_symm_apply _).symm
  have hy : ∀ k, (e.symm (χ k)).1.sequence_term ≠ (e₀ P.x).sequence_term := fun k h =>
    (e.symm (χ k)).2 ((hG.card_injectivity M ⟨C', e₀ P.x, ∅, by simp, by simp⟩ 0).1 h)
  refine ⟨C', p, e₀ P.x, fun k => (e.symm (χ k)).1, hp, hx, fun k l h => hψ ?_, Set.Subset.antisymm (fun w hw => ?_) ?_⟩
  · rw [← hχ, ← hχ, e.symm.injective (Subtype.ext h)]
  · have hw' : w ≠ (e₀ P.x).sequence_term := fun h => P.off (by rw [← hx, ← h]; exact hw)
    have hz := (L.mem_R_iff_zero hG hj hI hw').1 hw
    have c1 : ∀ y ∈ ({w} : Finset C'.X), IsClosed {y} := by
      simpa using singleton_is_closed hG ((map_ne_zero i).2 rational_in_zmultiples_implies_zero) (hz _ _ hf₀ ha₀)
    have c2 : (e₀ P.x).sequence_term ∉ ({w} : Finset C'.X) := by simpa using hw'.symm
    obtain ⟨J, left_kernel_of_one_minus_eps, -, j_prime_eq_j, h_fin_family, h_not_le_3, -⟩ := mk_val_x hG L.above c1 c2
    obtain ⟨N, _, _, _, θ, -, -, -, hθ, -⟩ := resolution_approximation_system.divisor_data.graded_section_existence_via_main_theorem M _ J j_prime_eq_j h_fin_family
    let _ : Algebra F N := ((algebraMap M N).comp (algebraMap F M)).toAlgebra
    have : IsScalarTower F M N := .of_algebraMap_eq fun _ => rfl
    obtain ⟨k, hk'⟩ := homomorphism_vanishing_on_ideal_is_in_list (I := I) ((composition_with_scalar_tower_injective N).comp hψ) (fun k a ha => by simp [hk k a ha])
      (ψ := val_tendsto_inf L.ring (θ ⟨0, h_not_le_3⟩)) fun a ha => by
        obtain ⟨f, hf⟩ := unit_ratio_is_in_image j a
        exact hθ _ _ ((left_kernel_of_one_minus_eps _ _ (L.lift_ring_compat hf)).2 fun y hy => by
          rw [Finset.mem_singleton.1 hy]
          exact hz f a hf ha)
    have h3 : θ ⟨0, h_not_le_3⟩ = (Algebra.ofId M N).comp (χ k) := restrict_scalars_injective L.ring (hk'.trans (AlgHom.ext fun a =>
      congrArg (algebraMap M N) (congrArg (fun φ => φ a) (hχ k)).symm))
    refine ⟨k, Finset.mem_singleton.1 (membership_in_delta hG (P := ⟨C', e₀ P.x, {w}, c1, c2⟩) L.above left_kernel_of_one_minus_eps (hy k)
      fun f b hf hb => ?_)⟩
    have h4 := hθ ⟨0, h_not_le_3⟩ b hb
    rw [h3] at h4
    exact (eval_neg_coeff_zero hG (frame_derivative_formula k f b hf)).2 ((map_eq_zero (algebraMap M N)).1 h4)
  · rintro _ ⟨k, rfl⟩
    refine (L.mem_R_iff_zero hG hj hI (hy k)).2 fun f a hf ha => (eval_neg_coeff_zero hG (frame_derivative_formula k _ _ (L.lift_ring_compat hf))).2 ?_
    rw [← restrict_scalars_apply, hχ, hk k a ha]

theorem pair_extension_implies_master_chain : large_prop_bundle → derivation_interpolation_data.main_structure → derivation_interpolation_data.valuation_subring_axioms → pair_extension_existence := fun s hG _ =>
  pair_extension_existence_under_hypotheses hG (s.alg_indep_valuation_order hG.tocone_hypotheses (s.h_adjoin_valuation hG.tocone_hypotheses))

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
