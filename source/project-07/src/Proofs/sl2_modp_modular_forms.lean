module
public import Proofs.weierstrass_isogeny_lattice
public import Proofs.elliptic_invariants_lattice
public import Proofs.qparam_expansion_approximation
public import Proofs.modular_form_uniqueness
public import Proofs.algebraic_dependence_height_bounds
public import Proofs.subfield_embedding_membership
public import Proofs.sl2_mod_p_reduction
public import Proofs.p_adic_condition_shift

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev sl2zmodp_pair_type (p : ℕ) : Type := {v : Fin 2 → ZMod p // v ≠ 0} × Fin 3

private theorem sl2_zmodp_mulVec_preserves_nonzero {p : ℕ} (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply boolean_component_weight
  have det_bound_divisibility : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at this
    exact this.symm
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, det_bound_divisibility, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private noncomputable instance sl2zmodp_pair_type.sl2zmodp_pair_mul_action (p : ℕ) :
    MulAction SL(2, ℤ) (sl2zmodp_pair_type p) where
  smul g a := (⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1, sl2_zmodp_mulVec_preserves_nonzero g a.1.2⟩, a.2)
  one_smul a := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1 = a.1.1
    simp
  mul_smul g h a := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1 =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private noncomputable def modular_form_eval_at_tau (p : ℕ) (a : sl2zmodp_pair_type p) (τ : ℍ) : ℂ :=
  (power_of_twelve_p a.2 p : ℂ) * scaled_weierstrass_triple a.2 p a.1.1 τ

private theorem modular_j_invariance (p : ℕ) (g : SL(2, ℤ)) (a : sl2zmodp_pair_type p) (τ : ℍ) :
    modular_form_eval_at_tau p (g • a) τ =
      (power_of_twelve_p a.2 p : ℂ) * scaled_weierstrass_triple a.2 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1) τ :=
  rfl

private theorem qparam_expansion_property.additivity_of_coefficient_sequence {p : ℕ} [Fact p.Prime] {A : ℕ} {f : ℍ → ℂ}
    {φ : ℕ → ℂ} (hφ : ∀ n, φ n ∈ cyclotomic_subring p) (hf : qparam_expansion_property p A f φ) (B : ℕ) :
    ∃ β : ℕ → cyclotomic_subring p, qparam_expansion_property p (A + B) f fun n => (β n : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun n => ⟨if B ≤ n then φ (n - B) else 0, ?_⟩, hf.shift B⟩
  split_ifs
  · exact hφ _
  · exact zero_mem _

private theorem root_of_monic_integral_is_integral_valuation_height_bounds_5 (F : Subfield ℂ) {z : ℂ} {P : Polynomial ℂ}
    (hP : P.Monic) (hc : ∀ i, P.coeff i ∈ F) (hz : P.eval z = 0) : IsIntegral F z := by
  have hl : P ∈ Polynomial.lifts F.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  refine ⟨q, hqm, ?_⟩
  change q.eval₂ F.subtype z = 0
  rw [← Polynomial.eval_map, hq, hz]

theorem pseudodifferential_structure.b_function_field_range (h_intro_var_14 : sl2_action_polynomial_identity) (scaled_lambda_bound_2 : j_invariant_approximation) (h_intro_58 : theta_modular_covariance)
    (computable_expression : existence_of_beta_sequence_valuation_height_bounds_5) (h_last_2 : distinct_vectors_ratio_approximation) (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (length_le_diam : j_equals_analytic_j_valuation_height_bounds_5)
    (hF : weierstrass_p_surjectivity_and_fiber_structure) {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} {L : Type} [Field L] (ι : L →+* ℂ)
    (hp : 1000 ≤ p)
    (hcyc : ∀ x ∈ cyclotomic_subring p, x ∈ ι.fieldRange) (τ : ℍ) (hj : modular_j_invariant_ratio τ ∈ ι.fieldRange)
    (hw : ∀ k v, v ≠ 0 → scaled_weierstrass_triple k p v τ ∈ ι.fieldRange) (hL : pseudodifferential_structure t N A r b β n m R)
    (i : Fin r) : b i τ ∈ ι.fieldRange := by
  classical
  obtain ⟨T, hTfin, h_span, f, γ, c, hfc, -, -, hfe, hfi, -⟩ := hL.sl2_action_extension_on_index_set
  have exp_nilpotent_intertiner : ∀ a : T ⊕ sl2zmodp_pair_type p, ∃ β' : ℕ → cyclotomic_subring p,
      qparam_expansion_property p (A + p) (Sum.elim f (modular_form_eval_at_tau p) a) fun k => (β' k : ℂ) := by
    rintro (a | w)
    · exact qparam_expansion_property.additivity_of_coefficient_sequence (fun k => (γ a k).2) (hfe a) p
    · obtain ⟨φ, hφ, phi_decomposition⟩ := computable_expression w.2 p w.1.1 w.1.2
      rw [add_comm]
      exact qparam_expansion_property.additivity_of_coefficient_sequence hφ phi_decomposition A
  choose β' hβ' using exp_nilpotent_intertiner
  have hinv : ∀ (g : SL(2, ℤ)) a τ', Sum.elim f (modular_form_eval_at_tau p) (g • a) (g • τ') =
      Sum.elim f (modular_form_eval_at_tau p) a τ' := by
    rintro g (a | w) τ'
    · exact hfi g a τ'
    · change modular_form_eval_at_tau p (g • w) (g • τ') = modular_form_eval_at_tau p w τ'
      rw [modular_j_invariance, h_intro_58]
      rfl
  let K := IntermediateField.adjoin ι.fieldRange
    (Set.range fun a : T ⊕ sl2zmodp_pair_type p => Sum.elim f (modular_form_eval_at_tau p) a τ)
  have hFE : ι.fieldRange ≤ K.toSubfield := fun x hx => K.algebraMap_mem ⟨x, hx⟩
  have h_theta_transformations : ∀ a, Sum.elim f (modular_form_eval_at_tau p) a τ ∈ K.toSubfield := fun a =>
    IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  have hint : ∀ a, IsIntegral ι.fieldRange (Sum.elim f (modular_form_eval_at_tau p) a τ) := by
    intro a
    obtain ⟨P, p_eq_maximal_ideal, hPc, hPe⟩ := algebraic_dependence_over_subfield_valuation_height_bounds_5 h_intro_var_14 (Sum.elim f (modular_form_eval_at_tau p)) (A + p)
      (fun a => ⟨fun k => (β' a k : ℂ), fun k => (β' a k).2, hβ' a⟩) hinv ι.fieldRange hcyc τ hj a
    exact root_of_monic_integral_is_integral_valuation_height_bounds_5 _ p_eq_maximal_ideal hPc hPe
  have : Algebra.IsAlgebraic ι.fieldRange K :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨a, rfl⟩; exact hint a)
  have halg : ∀ z ∈ K.toSubfield, ∃ P : Polynomial ℂ, P ≠ 0 ∧ (∀ k, P.coeff k ∈ ι.fieldRange) ∧
      P.eval z = 0 := by
    intro z hz
    have hi : IsIntegral ι.fieldRange (⟨z, hz⟩ : K) :=
      (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
    obtain ⟨q, hqm, hq⟩ := (IntermediateField.isIntegral_iff).1 hi
    refine ⟨q.map ι.fieldRange.subtype, (hqm.map _).ne_zero, fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact (q.coeff k).2
    · rw [Polynomial.eval_map]
      exact hq
  have h_b_le_e : b i τ ∈ K.toSubfield := by
    rw [← hfc i]
    exact h_theta_transformations (Sum.inl (c i))
  refine subfield_membership_via_embeddings ι.fieldRange K.toSubfield hFE halg (b i τ) h_b_le_e fun s hs => ?_
  obtain ⟨g, hg⟩ := sl2z_realizes_galois_action_on_functions h_intro_var_14 scaled_lambda_bound_2 (Sum.elim f (modular_form_eval_at_tau p)) β' (A + p) hβ'
    hinv (RingEquiv.refl _) (Equiv.refl _) (fun _ _ => rfl) K.toSubfield
    (fun x hx => hFE (hcyc x hx)) s (fun x hx => hs x (hcyc x hx)) τ τ h_theta_transformations (hFE hj)
    (hs _ hj).symm
  have nonzero_vector_bound : ∀ (k : Fin 3) v, v ≠ 0 →
      scaled_weierstrass_triple k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ = scaled_weierstrass_triple k p v τ := by
    intro k v boolean_component_weight
    have hmem : (power_of_twelve_p k p : ℂ) *
        scaled_weierstrass_triple k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ ∈ ι.fieldRange :=
      mul_mem (natCast_mem _ _) (hw k _ (sl2_zmodp_mulVec_preserves_nonzero g boolean_component_weight))
    have h3 : (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ =
        (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p v τ :=
      (hs _ hmem).symm.trans (hg (Sum.inr (⟨v, boolean_component_weight⟩, k)))
    refine mul_left_cancel₀ ?_ h3
    exact Nat.cast_ne_zero.2
      (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  obtain ⟨γ', h_gamma_bound_3, hden_2⟩ := theta_invariance_implies_congruence h_intro_58 h_last_2 left_kernel_of_one_minus_eps length_le_diam hF hp τ g nonzero_vector_bound
  have h4 : f (g • c i) τ = b i τ := by
    calc f (g • c i) τ = f (g • c i) (g • g⁻¹ • τ) := by rw [smul_inv_smul]
      _ = f (c i) (g⁻¹ • τ) := hfi g (c i) _
      _ = b i (γ' • τ) := by rw [hfc, hden_2]
      _ = b i τ := hL.level γ' i h_gamma_bound_3 τ
  have he : (⟨b i τ, h_b_le_e⟩ : K.toSubfield) =
      ⟨Sum.elim f (modular_form_eval_at_tau p) (g • Sum.inl (c i)) τ, h_theta_transformations _⟩ :=
    Subtype.ext h4.symm
  rw [he, hg (Sum.inl (c i))]
  exact congrFun (hfc i) τ

end valuation_height_bounds_4
