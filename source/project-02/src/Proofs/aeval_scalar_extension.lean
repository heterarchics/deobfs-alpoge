module
public import Proofs.transcendence_setup
public import Proofs.specialization_transcendence
public import Proofs.galois_derivation_conjugation
public import Proofs.symplectic_eval_ratio
public import Proofs.derivation_coefficient_map_2
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schuel_schanuel_height_transfer
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace equivariance_preserving

variable (S : number_field_setup)

def eval_poly_ring_hom (θ : S.k) (a : MvPolynomial (Option (Fin (S.r + 1))) ℤ) : MvPolynomial (Fin (S.r + 1)) S.E :=
  aeval (fun i : Option (Fin (S.r + 1)) => i.elim (C (algebraMap S.k S.E θ)) X) a

theorem aeval_option_map (θ : S.k) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (z : Fin (S.r + 1) → L) (a : MvPolynomial (Option (Fin (S.r + 1))) ℤ) :
    aeval z (eval_poly_ring_hom S θ a) = aeval (fun i => i.elim (algebraMap S.k L θ) z) a := by
  rw [eval_poly_ring_hom, ← AlgHom.restrictScalars_apply ℤ (aeval z), comp_aeval_apply]
  refine congrArg (fun w => aeval w a) (funext fun i => ?_)
  cases i with
  | none => simp [IsScalarTower.algebraMap_apply S.k S.E L]
  | some l => simp

theorem derivation_property_preserved_under_map {K₀ Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (ι : K₀ →ₐ[S.E] Ω) (P₀ : S.G.pointed_stalk_hom K₀)
    {D : Derivation S.E K₀ K₀} (hD : determinant_height_bound (fun U : Derivation S.E K₀ K₀ => S.derivation_component U P₀) D)
    {D' : Derivation S.E Ω Ω} (hD' : ∀ c, D' (ι c) = ι (D c)) :
    determinant_height_bound (fun V : Derivation S.E Ω Ω => S.derivation_component V (S.G.map S.homogeneous (ι.restrictScalars S.k) P₀)) D' := by
  set W := Submodule.span Ω (Set.range fun (U : Derivation S.E K₀ K₀) (_ : Unit) a => ι (S.derivation_component U P₀ a))
  have key : ∀ v ∈ W, (fun i a => D' (v i a)) ∈ W := by
    intro v frame_derivative_formula
    induction frame_derivative_formula using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨U, rfl⟩ := hx
      obtain ⟨U', hU'⟩ := hD U
      refine Submodule.subset_span ⟨U', funext fun _ => funext fun a => ?_⟩
      rw [hD']
      exact congrArg ι (congrFun hU' a).symm
    | zero =>
      convert W.zero_mem using 1
      funext i a
      simp
    | add x y _ _ hx hy =>
      convert W.add_mem hx hy using 1
      funext i a
      simp
    | smul c x hxW hx =>
      convert W.add_mem (W.smul_mem c hx) (W.smul_mem (D' c) hxW) using 1
      funext i a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
      ring
  intro V
  have hV : (fun _ : Unit => S.derivation_component V (S.G.map S.homogeneous (ι.restrictScalars S.k) P₀)) ∈ W :=
    (S.derivation_span_characterization ι (fun _ : Unit => P₀) _).1 ⟨V, fun _ => rfl⟩
  obtain ⟨V', hV'⟩ := (S.derivation_span_characterization ι (fun _ : Unit => P₀) _).2 (key _ hV)
  exact ⟨V', funext fun a => (congrFun (hV' ()) a).symm⟩

end equivariance_preserving

theorem reduce_ratio_well_defined (S : number_field_setup) {g : ℕ} {θ : S.k} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.transcendence_data_transcendence_setup g θ P o ξ C)
    {H : AddSubgroup (S.G.pointed_stalk_hom S.E)} (hH : H ≤ S.stabilizer_subgroup_transcendence_setup P) (gauss_valuation_on_polynomials : divisible_subgroup H)
    {a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ} {f : Ω} (hf : f ∈ C)
    (hab : f * aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) b = aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) a)
    {p : S.G.pointed_stalk_hom S.E} {x y : Fin (S.r + 1) → S.E} (hp : p.compatibility_condition_extension_data_boundedness x) (hx : def_specialization S.E ξ x)
    {s : S.G.pointed_stalk_hom S.E} (hs : s ∈ H) (hy : (p + s).compatibility_condition_extension_data_boundedness y) (hyo : y o = 1)
    (hbx : aeval (fun i => i.elim (algebraMap S.k S.E θ) x) b ≠ 0)
    (hby : aeval (fun i => i.elim (algebraMap S.k S.E θ) y) b ≠ 0) :
    aeval (fun i => i.elim (algebraMap S.k S.E θ) x) a / aeval (fun i => i.elim (algebraMap S.k S.E θ) x) b =
      aeval (fun i => i.elim (algebraMap S.k S.E θ) y) a / aeval (fun i => i.elim (algebraMap S.k S.E θ) y) b := by
  classical
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.exists_base_change_polynomial P
  have h_ratio_well_def := hgen
  obtain ⟨o', index_map_2, h_second_component_7, h_x_prime_2, -⟩ := h_ratio_well_def
  have h_maps_into : P.compatibility_condition_extension_data_boundedness fun l => K₀.val (index_map_2 l) := by
    rw [← hP₀]
    exact S.G.base_change_map_ideal_hom_spec S.homogeneous (K₀.val.restrictScalars S.k) h_x_prime_2
  obtain ⟨u, -, h_intro_132⟩ := h_maps_into.kernel_eq_image_pi_smul Γ.map_6
  have hu1 : 1 = u * K₀.val (index_map_2 o) := by
    have h := congrFun h_intro_132 o
    rwa [Γ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1] at h
  have h_eval_one : index_map_2 o ≠ 0 := fun h0 => by simp [h0] at hu1
  set poly_family : Fin (S.r + 1) → K₀ := fun l => index_map_2 l / index_map_2 o with ratio_seq_def
  have h_aeval_eq_8 : (fun l => K₀.val (poly_family l)) = ξ := by
    funext l
    have h1 : ξ l = u * K₀.val (index_map_2 l) := congrFun h_intro_132 l
    have kernel_nonzero : K₀.val (index_map_2 o) ≠ 0 := (map_ne_zero _).2 h_eval_one
    rw [ratio_seq_def, map_div₀, div_eq_iff kernel_nonzero, h1]
    linear_combination K₀.val (index_map_2 l) * hu1
  have h_bounded : P₀.compatibility_condition_extension_data_boundedness poly_family := by
    convert h_x_prime_2.smul (inv_ne_zero h_eval_one) using 1
    funext l
    simp [ratio_seq_def, div_eq_inv_mul]
  have h_34 : poly_family o = 1 := div_self h_eval_one
  have hcoe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, K₀.val (aeval poly_family q) = aeval ξ q := fun q => by
    rw [comp_aeval_apply, h_aeval_eq_8]
  set a' := equivariance_preserving.eval_poly_ring_hom S θ a
  set b' := equivariance_preserving.eval_poly_ring_hom S θ b
  have h_kahler_eq : aeval ξ b' ≠ 0 := fun h => hbx (by rw [← equivariance_preserving.aeval_option_map]; exact hx _ h)
  have hfab : f = aeval ξ a' / aeval ξ b' := by
    rw [eq_div_iff h_kahler_eq, equivariance_preserving.aeval_option_map, equivariance_preserving.aeval_option_map]
    exact hab
  set f₀ : K₀ := aeval poly_family a' / aeval poly_family b' with h_f0_def
  have hf₀ : K₀.val f₀ = f := by rw [h_f0_def, map_div₀, hcoe, hcoe, hfab]
  obtain ⟨CK, hN, hCK⟩ :=
    derivation_coefficient_map.exists_intermediate_field_for_annihilator (k := S.k) (ω := S.ω) (E := S.E) (K := K₀) S.closed h_second_component_7
  have h_tuple_eq_2 : ∀ U : Derivation S.E K₀ K₀, S.derivation_component U P₀ = derivation_coefficient_map.derivation_to_coefficient_map (E := S.E) S.ω o' index_map_2 U :=
    fun U => funext fun a => S.G.p_map_decomposition S.homogeneous a _ h_x_prime_2 h_second_component_7
  have h_forall_b_y : ∀ D : Derivation S.E K₀ K₀,
      determinant_height_bound (derivation_coefficient_map.derivation_to_coefficient_map (E := S.E) S.ω o' index_map_2) D → D f₀ = 0 := by
    intro D hD
    have h_etale_chart_2 : determinant_height_bound (fun U : Derivation S.E K₀ K₀ => S.derivation_component U P₀) D := by
      intro U
      obtain ⟨U', hU'⟩ := hD U
      exact ⟨U', by simpa only [h_tuple_eq_2] using hU'⟩
    obtain ⟨D', hD'⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (E := S.E) (C := K₀) (K := Ω) D
    have hst := equivariance_preserving.derivation_property_preserved_under_map S K₀.val P₀ h_etale_chart_2 (D' := D') fun c => hD' c
    rw [hP₀] at hst
    have hu : ∀ i, D' (algebraMap C Ω (Γ.u i)) = 0 := (Γ.stationary D').1 hst
    have valuation_compat_4 : D' f = 0 :=
      derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (D'.restrictScalars ℚ)
        (by rintro _ ⟨j, rfl⟩; exact hu j) ((Γ.closure f).1 ⟨⟨f, hf⟩, rfl⟩)
    have h1 := hD' f₀
    rw [show algebraMap K₀ Ω f₀ = K₀.val f₀ from rfl, hf₀, valuation_compat_4] at h1
    exact (algebraMap K₀ Ω).injective (h1.symm.trans (map_zero _).symm)
  have f0_in_ck : f₀ ∈ CK := hCK f₀ h_forall_b_y
  have hstab : S.stabilizer_subgroup_transcendence_setup P = S.stabilizer_subgroup_transcendence_setup P₀ := by
    rw [← hP₀, number_field_setup.stabilizer_subgroup_transcendence_setup, number_field_setup.stabilizer_subgroup_transcendence_setup, S.degree_invariant_under_map]
  have hHs : H ≤ S.stabilizer_subgroup_transcendence_setup P₀ := hstab ▸ hH
  obtain ⟨T, hT⟩ := number_field_setup.is_denominator.exists_aut_translating S hgen
  set τ : K₀ →ₐ[S.E] K₀ := (T (.ofAdd ⟨s, hHs hs⟩) : K₀ →ₐ[S.E] K₀)
  have hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P₀ = P₀ + S.const K₀ s := hT ⟨s, hHs hs⟩
  have h_third_component_6 : τ f₀ = f₀ :=
    prop_main_implication_group3.automorphism_fixes_intermediate_field S hgen hHs gauss_valuation_on_polynomials h_second_component_7 h_x_prime_2 CK hN hs τ hτ f₀ f0_in_ck
  have hrel : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval poly_family q = 0 → eval x q = 0 := fun q hq => by
    rw [← aeval_eq_eval]
    exact hx q (by rw [← hcoe, hq, map_zero])
  have h_dist_bound_5 : eval x b' ≠ 0 := by rwa [← aeval_eq_eval, equivariance_preserving.aeval_option_map]
  have eval_ne_zero_3 : eval y b' ≠ 0 := by rwa [← aeval_eq_eval, equivariance_preserving.aeval_option_map]
  have key := prop_main_implication_group3.ratio_invariance_under_galois_action S h_bounded h_34 τ hτ h_third_component_6 hp hrel hy hyo h_dist_bound_5 eval_ne_zero_3
  simp only [← aeval_eq_eval, a', b', equivariance_preserving.aeval_option_map] at key
  exact key

end valuation_height_bounds_3.derivation_height_main.schuel_schanuel_height_transfer
