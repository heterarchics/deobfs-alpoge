import Proofs.graded_module_annihilation
import Proofs.derivations_tau_algebraicity
import Proofs.wronskian_transcendence_2
import Proofs.weighted_homogeneous_interpolation

set_option autoImplicit false
set_option linter.all false
namespace transcendence_main_conjectures.transcendence_basis_height_assembly.V
open IntermediateField Set Filter derivation_approximation_framework derivation_approximation_framework.wronskian_resultant_transcendence_invariance transcendence_bounded_freeness.dual_pair_separation.J valuation_derivation_bounds_2.height_polynomial_embedding
open transcendence_bounded_freeness.dual_pair_separation (approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem combined_construction (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (pow : derivation_approximation_framework.steinberg_definition) (ultrafilter_limit_property_holds : derivation_approximation_framework.ultrafilter_limit_property) {Ω R τ κ κ' : Type} [Field Ω] [Field R] [Algebra dual_algebraic_closure_Q Ω] [Algebra Ω R]
    [Algebra dual_algebraic_closure_Q R] [IsScalarTower dual_algebraic_closure_Q Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {t : τ → Ω} {y : κ → R} {D : κ → Derivation Ω R R} (tangent_struct : field_extension_finitely_generated dual_algebraic_closure_Q Ω) (tb : IsTranscendenceBasis dual_algebraic_closure_Q t) (hD : tangent_space_structure y D)
    (property_transfer_to_module : algebraic_elements_in_bottom Ω R) {W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q} (hW : GoodValuationFamily W) {m m' c' l' : ℕ} {b' : Fin l' → Ω} {V : Submodule Ω R} (perm_invariant_family_pointwise : V.FG) {x₀ : κ' → R}
    (m1 : 1 < m) {F : ℕ → Set R} (hF : ∀ p, ∀ g ∈ F p, g ∈ V ∧ g ∈ W R p)
    (hh : ∀ᶠ p in approximation_transfer_3, p % m = 1 → ∃ h ∈ F p, reduction_mod_W (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, reduction_mod_W (W R p) g = reduction_mod_W _ h * reduction_mod_W _ (x₀ i))
    (hM : ∀ (I : Type) [Fintype I] [DecidableEq I], universal_embedding_property dual_algebraic_closure_Q Ω R I fun L _ _ _ _ ι => ∃ M : Submodule dual_algebraic_closure_Q L, M.FG ∧
      (∀ g ∈ M, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι m' c' b' g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in approximation_transfer_3, p % m = 1 → valuation_determinant_bounds W ι p (F p) M) :
    ∃ (r : ℕ) (ψ : Fin r → R) (h : R), LinearIndependent Ω ψ ∧ (∀ i, ψ i ∈ V) ∧ h ≠ 0 ∧
      (∀ c ∈ insert 1 (range x₀), h * c ∈ derivation_approximation_framework.span_of_images Ω ψ) ∧ ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω),
        universal_embedding_property dual_algebraic_closure_Q Ω R (Λ × Fin r) fun _ _ _ _ _ ι => good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι m' c' b' (g • single_element ψ ι) := by
  have := char_zero_extension dual_algebraic_closure_Q Ω
  have : good_ring dual_algebraic_closure_Q dual_algebraic_closure_Q := finitely_generated_over_Q_transfer (fg_top_iff.2 inferInstance)
  have := finitely_generated_over_Q_transfer tangent_struct
  have := finitely_generated_over_Q_transfer (tangent_struct.trans hD.fg)
  obtain ⟨ν, ψ, li, rfl⟩ := fg_implies_finite_span perm_invariant_family_pointwise
  obtain ⟨U, hU, hm⟩ := ultrafilter_primes_congruent_one m m1
  replace hU : (U : Filter ℕ) ≤ approximation_transfer_3 := hU
  obtain ⟨r, B, hB⟩ := uniform_basis_across_ultrafilter U (fun p => residue_field_of_W (W Ω p)) fun p => valuation_reduced_set (residue_ring_hom_residue_ring_homomorphism (W Ω p)) ψ (F p)
  have hF' : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g := by
    filter_upwards [hU (eventually_nonempty_reduction hW Ω R), hU (eventually_finite_set_in_reduction hW ψ), hU (hW.ind Ω R _ _ li)] with p o m1 l1 g hg
    obtain ⟨o⟩ := o
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hF p g hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 (hF p _ hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → dual_algebraic_closure_Q), LinearIndependent dual_algebraic_closure_Q w ∧
      (∀ (c : Fin n → dual_algebraic_closure_Q) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), universal_embedding_property dual_algebraic_closure_Q Ω R I fun _ _ _ _ _ ι =>
        good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι m' c' b' (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, c i • w i))) ∧ ∀ᶠ p in U, reduction_valuation_roth.value_group_of_family (W dual_algebraic_closure_Q p) (T p) = 1 ∧
        ∃ (a : (Fin N × Fin r → Fin ν) → W Ω p) (c : residue_field_of_W (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧
          residue_ring_hom_residue_ring_homomorphism (W Ω p) ∘ a = fun J => c * product_of_dets_over_lambda (B p) J := by
    intro N
    obtain ⟨L, _, _, ι, power_2⟩ := pow.1 Ω R hD.fg (Fin N × Fin r)
    let _ : Algebra dual_algebraic_closure_Q L := ((algebraMap Ω L).comp (algebraMap dual_algebraic_closure_Q Ω)).toAlgebra
    have : IsScalarTower dual_algebraic_closure_Q Ω L := .of_algebraMap_eq fun _ => rfl
    obtain ⟨fL, -, -, h_convex_comb_3, lL, -, mp⟩ := pow.2 Ω R hD.fg property_transfer_to_module L _ ι power_2
    have := finitely_generated_over_Q_transfer (tangent_struct.trans fL)
    obtain ⟨M, quadratic_form_expr, ceil_ratio_k, sM⟩ := hM _ L ι power_2
    obtain ⟨n, w, T, lw, hw, hT⟩ := borel_step hW hU ψ ι (lL _ ψ li) hF' hB quadratic_form_expr (fun g hg => element_in_span_is_evaluation ψ ι (ceil_ratio_k g hg).2)
      (by
        filter_upwards [hU sM, hm] with p h1 h2
        intro _ T e
        exact h1 h2 T e)
    refine ⟨n, w, T, lw, fun c I _ _ e L' _ _ _ _ ι' scale_submodule => pred_extension_iff.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, ev_of_multilinear_vector]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding scale_submodule
    have g1 := transcendence_basis_invariance lifted_char_poly_eval (t := t) (y := y) ((Equiv.prodCongrRight π).trans e) α hα (tangent_struct.trans fL) (transcendence_basis_glue tb (h_convex_comb_3 κ y hD.tb)) (ceil_ratio_k _ ha).1
    rw [ev_commutes_with_algebra_map_wronskian_resultant_transcendence_invariance] at g1
    simp only [hα] at g1
    exact pred_extension_iff.2 g1
  choose n w T lw prod_X_over_list hT using all
  obtain ⟨T', n0, H⟩ := ultrafilter_limit_property_holds W hW U hU n (fun p v => T v.1 p v.2) fun N => (hT N).mono fun p h => h.1
  have s0 : ∀ N, ∑ i, T' ⟨N, i⟩ • w N i ≠ 0 := fun N z =>
    (n0 N).elim fun i h => h (Fintype.linearIndependent_iff.1 (lw N) (fun i => T' ⟨N, i⟩) z i)
  obtain ⟨J₁, left_kernel_of_one_minus_eps⟩ := Function.ne_iff.1 (s0 1)
  obtain ⟨J₀, rfl⟩ : ∃ J₀ : Fin r → Fin ν, J₁ = J₀ ∘ Prod.snd :=
    ⟨fun x => J₁ (0, x), funext fun p => congrArg J₁ (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  obtain ⟨r1, -⟩ := pass (κ := fun p => residue_field_of_W (W Ω p)) (O := fun p => W Ω p) (fun p => residue_ring_hom_residue_ring_homomorphism (W Ω p))
    (fun p a z => (residue_map_eq_zero_iff_valuation_lt_one a.2).1 ((residue_coeq a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, exists_derivative_operator⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => left_kernel_of_one_minus_eps ((congrFun exists_derivative_operator J₀).trans z)
  rw [exists_derivative_operator] at r1
  have pr := fun N => proportional_if_cross_ratio_zero u0 (s0 N) (r1 N)
  have h_indep_pair_9 := algebraic_independent_cons li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine left_kernel_of_one_minus_eps ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, product_of_dets_over_lambda, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨μ, φ, c, h_restrict_left, hc⟩ := filtration_matroid (Ω := Ω) ψ x₀
  obtain ⟨q, hq, eq⟩ := linear_map_preserves_reduction (Q := dual_algebraic_closure_Q) (n := n) 1 (w 1)
  obtain ⟨a, a0, derivation_pair_in_closure, total_scale⟩ := transfer_with_update_constraints (κ := fun p => residue_field_of_W (W Ω p)) (O := fun p => W Ω p) (fun p => residue_ring_hom_residue_ring_homomorphism (W Ω p))
    (fun p a z => (residue_map_eq_zero_iff_valuation_lt_one a.2).1 ((residue_coeq a).trans z)) (H Ω) (fun _ => nonvanishing_of_independent_determinant) (fun J : Fin r → Fin ν => q (J ∘ Prod.snd)) (fun _ => hq _) c J₀
    (fun J => (eq T' _).trans (congrFun exists_derivative_operator J)) u0 (by
      filter_upwards [hT 1, hB, hF', hU hh, hm, hU (eventually_nonempty_reduction hW Ω R), hU (eventually_finite_set_in_reduction hW ψ), hU (eventually_finite_set_in_reduction hW φ), hU (eventually_finite_set_in_reduction hW x₀), hU (hW.ind Ω R _ _ h_restrict_left),
        hU (eventually_finite_set_in_reduction hW (Function.uncurry c))] with p hT hB hF' hh hm o m1 double_poly_map implication_chain q_times_H1_times_exp_le_H1_pi galois_division_valuation
      obtain ⟨o⟩ := o
      have transfer_integral_closure : ∀ x y, c x y ∈ W Ω p := fun x y => galois_division_valuation (x, y)
      obtain ⟨-, u, d, e1, e2⟩ := hT
      obtain ⟨h, h1, h0, hg⟩ := hh hm
      choose g g1 g2 using hg
      have ex : ∀ o : Option κ', ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = o.elim h g ∧ o.elim h g ∈ F p := fun o => by
        cases o with
        | none => exact (hF' h h1).imp fun _ e => ⟨e, h1⟩
        | some i => exact (hF' _ (g1 i)).imp fun _ e => ⟨e, g1 i⟩
      choose a idempotent_commutes_with_a fa using ex
      refine ⟨fun J => u (J ∘ Prod.snd), fun x y => ⟨c x y, transfer_integral_closure x y⟩, fun x => residue_ring_hom_residue_ring_homomorphism _ (a x.1 x.2),
        fun J => (eq (fun v => T v.1 p v.2) _).trans (congrFun e1 _), fun _ _ => rfl, fun z => h0 ?_, fun y' => ?_, fun o j => ?_⟩
      · refine (congrArg (reduction_mod_W (W R p)) (idempotent_commutes_with_a none).symm).trans ((map_sum_linear m1 (a none)).trans (Finset.sum_eq_zero fun j _ => ?_))
        exact (congrArg (· • reduction_mod_W (W R p) (ψ j)) (congrFun z (none, j))).trans (zero_smul _ _)
      · obtain ⟨i, l⟩ := y'
        have eval_rename_sum_inr_eq_aeval_map : ∑ l, (∑ x : Option κ' × Fin ν, (a x.1 x.2 : Ω) * c x (i, l)) • φ l = g i - h * x₀ i :=
          (hc (fun x => a x.1 x.2) i).trans (congrArg₂ (fun s t => s - t * x₀ i) (idempotent_commutes_with_a (some i)) (idempotent_commutes_with_a none))
        have choice_I2_lower_bound := (hF p _ (g1 i)).2
        have choice_alpha_exponential_bound := mul_mem (hF p _ h1).2 (implication_chain i)
        have bounded_rational_projection_with_lifting_main_implication_chains := (co double_poly_map q_times_H1_times_exp_le_H1_pi (eval_rename_sum_inr_eq_aeval_map ▸ sub_mem choice_I2_lower_bound choice_alpha_exponential_bound)).2 (by rw [eval_rename_sum_inr_eq_aeval_map, indicator_subtractive_on_set choice_I2_lower_bound choice_alpha_exponential_bound, indicator_multiplicative_on_set (hF p _ h1).2 (implication_chain i), g2, sub_self]) l
        rw [norm_sum_x _ fun x => mul_mem (a x.1 x.2).2 (transfer_integral_closure x (i, l))] at bounded_rational_projection_with_lifting_main_implication_chains
        refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) bounded_rational_projection_with_lifting_main_implication_chains
        exact ((indicator_multiplicative_on_set (a x.1 x.2).2 (transfer_integral_closure x (i, l))).trans (congrArg₂ (· * ·) (residue_coeq (a x.1 x.2)) (residue_of_mem (transfer_integral_closure x (i, l))))).symm
      · have eval_rename_sum_inr_eq_aeval_map : ∀ J : Fin r → Fin ν, residue_ring_hom_residue_ring_homomorphism (W Ω p) (u (J ∘ Prod.snd)) = d * det_of_composed_matrix (B p) J := fun J =>
          (congrFun e2 _).trans (congrArg (d * ·) (Fin.prod_univ_one _))
        simp only [eval_rename_sum_inr_eq_aeval_map]
        exact resultant_span_element_vanishes d (B p) (e := residue_ring_hom_residue_ring_homomorphism (W Ω p) ∘ a o) (hB.2.1 ⟨a o, (idempotent_commutes_with_a o).symm ▸ fa o, rfl⟩) J₀ j)
  have eval_mv_poly_map : ∀ i, ∑ j, a (some i, j) • ψ j = (∑ j, a (none, j) • ψ j) * x₀ i := fun i =>
    sub_eq_zero.1 ((hc a i).symm.trans (Finset.sum_eq_zero fun l _ => by rw [derivation_pair_in_closure, zero_smul]))
  have sp := fun o => vanishing_dual_implies_span_membership ψ u0 (e := fun j => a (o, j)) (total_scale o)
  refine ⟨r, _, ∑ j, a (none, j) • ψ j, h_indep_pair_9, fun i => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
    fun z => a0 (funext fun x => ?_), ?_, fun Λ _ _ => ?_⟩
  · rcases x with ⟨_ | i, j⟩
    · exact Fintype.linearIndependent_iff.1 li (fun j => a (none, j)) z j
    · exact Fintype.linearIndependent_iff.1 li (fun j => a (some i, j)) ((eval_mv_poly_map i).trans (by rw [z, zero_mul])) j
  · rintro _ (rfl | ⟨i, rfl⟩)
    · rw [mul_one]
      exact sp none
    · rw [← eval_mv_poly_map]
      exact sp (some i)
  obtain ⟨g, degree_bound_s, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, degree_bound_s, fun L _ _ _ _ ι power_2 => ?_⟩
  have g1 := prod_X_over_list _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι power_2
  beta_reduce at g1
  rw [e, map_smul, ev_of_determinant_vector] at g1
  have e2 : single_element (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [single_element, map_sum, map_smul]
  show good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι m' c' b' (g • single_element (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1

theorem gt_degree_membership {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {n m : ℕ} (e : Fin n ≃ σ)
    {D : σ → Derivation k K K} {g : K} (h : GT.integrality_condition_valuation_transcendence (D ∘ e) m g) : g ∈ cubic_rational_function_identity D m := pred_intersection_iff.2 fun O o => by
  obtain ⟨a, u, rfl⟩ := h O o.1 o.2
  refine ⟨fun i => u (e.symm i), fun i => (u _).2, ?_⟩
  have e1 : (Matrix.of fun i j => (D ∘ e) i (u j : K)).det = wronskian_det_derivation_valuation_bounds_6 D fun i => (u (e.symm i) : K) := by
    refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self e _)
    ext a b
    exact congrArg (fun x => D (e a) (u x : K)) (e.symm_apply_apply b).symm
  rw [e1, map_mul, map_pow]
  exact mul_le_mul_left (O.valuation_le_one a) _

end transcendence_main_conjectures.transcendence_basis_height_assembly.V
