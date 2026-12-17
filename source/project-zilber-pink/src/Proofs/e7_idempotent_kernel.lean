import Proofs.centralizer_subalgebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module NumberField
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation embedding_injective_transfer_structure_congruence embedding_mul_vec)
open W (theta_functoriality integrality_conditions_main irreducibility_and_nonzero)
variable {F : Type} [Field F] [NumberField F] {D₀ D : data_bundle_almost_complex_lattice_automorphic}
structure e7_structure (ι : compatible_embedding_structure D₀ D) (ω : F →+* sq_matrix D.n ℚ) (e : sq_matrix D₀.n F) (P : algebraic_structure_data_centralizer_adjoin_approximation D₀.n D.n F) : Prop where
  submatrix_2 : irreducibility_and_nonzero D
  quarter_min : ∃ X, theta_functoriality D₀ D ι 1 X
  exists_commute : Set.range ω = W.commutant_of_lie_element D
  energy_vector : ∀ a, cast_vec_int_to_rat a ∈ Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : vec_2 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ cast_vec_int_to_rat x}
  lt : lie_algebra_basis_structure D₀.L e P
  log_house : intertwines_ad D.L D₀.L P
  om : ∀ f, P * map_int_poly_to_rat F (ω f) = f • P
  io : P * map_int_poly_to_rat F ι = e
theorem e7_existence [IsTotallyReal F] (s : irreducibility_and_nonzero D₀) {ε : sq_matrix D₀.n F} (c : ε ∈ compose_single D₀.L F) (id : ε * ε = ε) (ε0 : ε ≠ 0)
    (e2 : ∀ X ∈ compose_single D₀.L F, ∃ t : F, X * ε = t • ε) : ∃ D ι ω P, e7_structure (D := D) ι ω ε P := by
  obtain ⟨m, P, hm, h⟩ := energy_vector c id
  obtain ⟨L', l⟩ := h.p_adic_span_submodule
  obtain ⟨ω, hω⟩ := h.alternating_bilinear_form_siegel_parabolic_covering
  obtain ⟨ι, hι⟩ := h.P_int_matrix_surjective_onto_idempotent_image (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ special_mu_set D₀.L) => h.scaled_y0 l hι p
  have gen : ∀ f x, P *ᵥ p_adic_val F (ω f *ᵥ centralizer_idempotent_matrix_embedding.map_int_to_rat ι *ᵥ x) = ε *ᵥ (f • p_adic_val F x) := fun f x => by
    rw [← matrix_rat_cast_vec_mul, ← matrix_rat_cast_vec_mul, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have col_dot_symm : ∀ x w, P *ᵥ p_adic_val F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ centralizer_idempotent_matrix_embedding.map_int_to_rat ι *ᵥ Pi.single i 1 := fun x w q => h.vector_injectivity_under_P (by
    rw [show p_adic_val F (∑ i, ω (w i) *ᵥ centralizer_idempotent_matrix_embedding.map_int_to_rat ι *ᵥ Pi.single i 1) = ∑ i, p_adic_val F (ω (w i) *ᵥ centralizer_idempotent_matrix_embedding.map_int_to_rat ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [p_adic_val, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, single_embedding_idempotent])
  have dq := fun x => col_dot_symm x (P *ᵥ p_adic_val F x) (by rw [mulVec_mulVec, h.span_implies])
  have mem_A_j_div_mem_A_j : ∀ x, P * map_int_poly_to_rat F (ad L' ℚ (centralizer_idempotent_matrix_embedding.map_int_to_rat ι *ᵥ x)) = map_int_poly_to_rat F (ad D₀.L ℚ x) * P := fun x => by
    rw [← ad_commutes_with_cast, l, ← matrix_rat_cast_vec_mul, mulVec_mulVec, hι, h.ad_invariant_under_idempotent, ad_commutes_with_cast]
  have log_house : ∀ x, centralizer_idempotent_matrix_embedding.map_int_to_rat ι * ad D₀.L ℚ x = ad L' ℚ (centralizer_idempotent_matrix_embedding.map_int_to_rat ι *ᵥ x) * centralizer_idempotent_matrix_embedding.map_int_to_rat ι := fun x => h.P_cast_injective_on_matrices (by
    rw [matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mem_A_j_div_mem_A_j, Matrix.mul_assoc _ P, hι, ← ad_commutes_with_cast, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c])
  have ker := (s.2 (LinearMap.ker (centralizer_idempotent_matrix_embedding.map_int_to_rat ι).mulVecLin) fun x y (e : centralizer_idempotent_matrix_embedding.map_int_to_rat ι *ᵥ y = 0) => show centralizer_idempotent_matrix_embedding.map_int_to_rat ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, log_house, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show centralizer_idempotent_matrix_embedding.map_int_to_rat ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        matrix_rat_cast_zero, Matrix.mul_zero])
  have gamma_bound_to_self_bound : ∀ f, ω f ∈ compose_single L' ℚ := fun f => mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun z => h.P_cast_injective_on_matrices (by
    rw [matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, ← ad_commutes_with_cast, Matrix.smul_mul, l, Matrix.mul_assoc, hω, Matrix.mul_smul])
  have exists_commute : ∀ ψ ∈ compose_single L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * map_int_poly_to_rat F (ψ * centralizer_idempotent_matrix_embedding.map_int_to_rat ι) ∈ compose_single D₀.L F := commute_with_ad_implies_centralizer fun x => by
      rw [Matrix.mul_assoc, ← matrix_map_rat_cast_mul, Matrix.mul_assoc, log_house, ← Matrix.mul_assoc ψ, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 a, Matrix.mul_assoc, matrix_map_rat_cast_mul,
        ← Matrix.mul_assoc, mem_A_j_div_mem_A_j, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ b
    rw [centralizer_elements_commute_under_action D₀.mem b c, ← Matrix.mul_assoc, h.span_implies, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← matrix_map_rat_cast_mul] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, centralizer_elements_commute_under_action (pt _ D₀.mem) (gamma_bound_to_self_bound t) (gamma_bound_to_self_bound _), centralizer_elements_commute_under_action (pt _ D₀.mem) a (gamma_bound_to_self_bound _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.P_cast_injective_on_matrices q, ← mulVec_mulVec]
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, centralizer_idempotent_matrix_embedding.map_int_to_rat ι, ω, P, unit_condition_implies_W (fun z => s.1 ?_) fun a u z => ?_, ⟨(transpose_relation L' ℤ).det.natAbs,
    ⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, log_house, fun y a => linear_map_preserves_solution_set pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, Set.ext fun ψ => ⟨?_, fun a => exists_commute ψ (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 a)⟩, fun x => ?_, h, l, hω, hι⟩
  · have : D₀.y₀ ∈ real_span_lie ((⊥ : nat_le_mul_class m).comap (centralizer_idempotent_matrix_embedding.map_int_to_rat ι).mulVecLin) := span_rational_comap_iff.2 ((show map_to_real_x (centralizer_idempotent_matrix_embedding.map_int_to_rat ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (real_span_le_iff (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := exists_commute a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (gamma_bound_to_self_bound _), rfl⟩
  · rintro ⟨f, rfl⟩
    exact mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (gamma_bound_to_self_bound f)
  · obtain ⟨P₀, q⟩ := h.int
    rw [col_dot_symm (cast_vec_int_to_rat x) (option_elim_int F ∘ (P₀ *ᵥ fun i => x i)) (by
      rw [ring_hom_map_matVec_mul, mulVec_mulVec, ← q]
      exact congrArg _ (funext fun i => (Rat.cast_intCast _).trans (map_intCast (option_elim_int F) _).symm))]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, Pi.single i 1, by rw [single_map_id]; rfl⟩
variable {l : ℕ} [Fact l.Prime] {ι : compatible_embedding_structure D₀ D} {ω : F →+* sq_matrix D.n ℚ} {e : sq_matrix D₀.n F} {P : algebraic_structure_data_centralizer_adjoin_approximation D₀.n D.n F} (i : F →+* def_null_condition l)
variable (P) in
def conditional_select : vec_2 D.n ℚ_[l] →ₗ[ℚ_[l]] vec_2 D₀.n (def_null_condition l) :=
  (P.map i).mulVecLin.restrictScalars ℚ_[l] ∘ₗ (Algebra.linearMap ℚ_[l] (def_null_condition l)).compLeft _
omit [NumberField F] in
theorem restricted_map_evaluation (b : vec_2 D.n ℚ_[l]) : conditional_select P i b = P.map i *ᵥ (ack_monotone_add l ∘ b) := rfl
variable (P) in
structure shift_le_x (ε : sq_matrix D.n ℚ_[l]) : Prop where
  c : ε ∈ compose_single D.L ℚ_[l]
  id : ε * ε = ε
  ker : ∀ b, conditional_select P i b = 0 ↔ ε *ᵥ b = 0
variable {i} {ε : sq_matrix D.n ℚ_[l]} {a b : vec_2 D.n ℚ_[l]} {V : is_symplectic_form D.n ℚ_[l]}
omit [NumberField F] in
theorem shift_le_x.span_implies (t : shift_le_x P i ε) (b : vec_2 D.n ℚ_[l]) : conditional_select P i (ε *ᵥ b) = conditional_select P i b :=
  sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((t.ker _).2 (by rw [mulVec_sub, mulVec_mulVec, t.id, sub_self])))
omit [NumberField F] in
theorem shift_le_x.inj (t : shift_le_x P i ε) (u : ε *ᵥ a = a) (v : ε *ᵥ b = b) (h : conditional_select P i a = conditional_select P i b) : a = b := by
  have := (t.ker (a - b)).1 (by rw [map_sub, h, sub_self])
  rwa [mulVec_sub, u, v, sub_eq_zero] at this
namespace e7_structure
variable (h : e7_structure ι ω e P)
include h
omit [Fact l.Prime] in
theorem gamma_bound_to_self_bound (f : F) : ω f ∈ compose_single D.L ℚ := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 (h.exists_commute.le ⟨f, rfl⟩)
omit [Fact l.Prime] in
theorem int (b : 𝓞 F) : ∃ A, ω b = frobenius_lift_framework.map_int_to_rat A := by
  obtain ⟨P₀, q⟩ := h.lt.int
  obtain ⟨B, r⟩ := h.lt.P_int_matrix_surjective_onto_idempotent_image (b • P₀)
  refine ⟨B, h.lt.P_cast_injective_on_matrices ((h.om b).trans (Eq.trans ?_ r.symm))⟩
  rw [q, ← Matrix.mul_smul]
  exact congrArg _ (Matrix.ext fun _ _ => (map_mul (option_elim_int F) _ _).symm)
omit [Fact l.Prime] in
theorem scaled_sum_in_span (a : vec_2 D.n ℤ) : cast_vec_int_to_rat a ∈ Submodule.span ℤ {v | ∃ z x, E.commutant_of_lie_element D ⊤ z ∧ v = frobenius_lift_framework.map_int_to_rat z *ᵥ ι *ᵥ cast_vec_int_to_rat x} := by
  refine Submodule.span_mono ?_ (h.energy_vector a)
  rintro _ ⟨b, x, rfl⟩
  obtain ⟨A, r⟩ := h.int b
  refine ⟨A, x, fun a _ => ⟨trivial, fun b' _ => embedding_injective_transfer_structure_congruence ?_⟩, by rw [r]⟩
  simp only [embedding_mul_vec]
  rw [show transfer_structure_congruence.map_int_to_rat (ad D.L ℤ a) = _ from map_ad_map (Int.castRingHom ℚ) a]
  exact ad_commutes_with_embed (r ▸ h.gamma_bound_to_self_bound b : frobenius_lift_framework.map_int_to_rat A ∈ _) _ _
theorem commutator_x (a b) : conditional_select P i (ad D.L ℚ_[l] a *ᵥ b) = ad D₀.L _ (conditional_select P i a) *ᵥ conditional_select P i b := by
  rw [restricted_map_evaluation, ring_hom_map_matVec_mul, map_ad_map, (relation_preserved_under_ring_map_e7_padic_matrix_and_dense_action i h.log_house).commutator_x, restricted_map_evaluation, restricted_map_evaluation]
theorem pm {r : ℕ} (A : algebraic_structure_data_centralizer_adjoin_approximation D.n r ℚ) (b) : conditional_select P i (map_int_poly_to_rat ℚ_[l] A *ᵥ b) = (P * map_int_poly_to_rat F A).map i *ᵥ (ack_monotone_add l ∘ b) := by
  rw [restricted_map_evaluation, ring_hom_map_matVec_mul, rational_matrix_map_field_hom, mulVec_mulVec, Matrix.map_mul, rational_matrix_map_field_hom]
theorem proj_omega_action (f : F) (b) : conditional_select P i (map_int_poly_to_rat ℚ_[l] (ω f) *ᵥ b) = i f • conditional_select P i b := by
  rw [h.pm, h.om, restricted_map_evaluation, ← smul_mulVec]
  exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_mul i _ _)
theorem iInf_mem_x (b) : conditional_select P i (map_int_poly_to_rat ℚ_[l] ι *ᵥ b) = e.map i *ᵥ (ack_monotone_add l ∘ b) := by rw [h.pm, h.io]
theorem perm_cond_apply (b) : e.map i *ᵥ conditional_select P i b = conditional_select P i b := by rw [restricted_map_evaluation, mulVec_mulVec, ← Matrix.map_mul, h.lt.span_implies]
theorem e_map_i_idempotent : e.map i ∈ compose_single D₀.L (def_null_condition l) ∧ e.map i * e.map i = e.map i := ⟨central_element_map_field_hom i h.lt.cf, by rw [← Matrix.map_mul, h.lt.id]⟩
theorem top {N : is_symplectic_form D₀.n (def_null_condition l)} (u : ∀ b, conditional_select P i b ∈ N) (x) : e.map i *ᵥ x ∈ N :=
  universal_membership_in_submodule (V := N.comap (e.map i).mulVecLin) (fun v => by
    rw [Submodule.mem_comap, mulVecLin_apply, ← vector_map_field_hom (ack_monotone_add l), ← h.iInf_mem_x]; exact u _) x
variable (i) in
theorem existence_of_valid_Q_relation_factorization_and_transfer_2 : ∃ ε, shift_le_x P i ε := by
  obtain ⟨ε, c, d, r⟩ := existence_of_commuting_projection D.mem (N := LinearMap.ker (conditional_select P i)) (top_contains_X.2 fun x b u => by
    rw [LinearMap.mem_ker, h.commutator_x, LinearMap.mem_ker.1 u, mulVec_zero])
  refine ⟨1 - ε, sub_mem (one_mem _) c, IsIdempotentElem.one_sub d, fun b => ?_⟩
  rw [← LinearMap.mem_ker, ← r, idempotent_range_iff_fixed d, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]
theorem lift_matrix_invariance (s : ∀ f, ∀ v ∈ V, map_int_poly_to_rat ℚ_[l] (ω f) *ᵥ v ∈ V) {c} (m : c ∈ Algebra.adjoin ℚ_[l] (Set.range i)) :
    ∀ w ∈ V.map (conditional_select P i), c • w ∈ V.map (conditional_select P i) := by
  induction m using Algebra.adjoin_induction with
  | mem c m => exact fun _ ⟨v, u, q⟩ => m.elim fun f r => ⟨_, s f v u, by rw [h.proj_omega_action, r, q]⟩
  | algebraMap c => exact fun w u => by rw [algebraMap_smul]; exact Submodule.smul_mem _ c u
  | add a b _ _ p q => exact fun w u => by rw [add_smul]; exact add_mem (p w u) (q w u)
  | mul a b _ _ p q => exact fun w u => by rw [mul_smul]; exact p _ (q w u)
theorem mem_open_map_mul (t : shift_le_x P i ε) (s : ∀ f, ∀ v ∈ V, map_int_poly_to_rat ℚ_[l] (ω f) *ᵥ v ∈ V) (m : conditional_select P i b ∈ Submodule.span (def_null_condition l) (conditional_select P i '' (V : Set _))) :
    ε *ᵥ b ∈ V := by
  let A := Algebra.adjoin ℚ_[l] (Set.range i)
  let E := A.toIntermediateField fun x u => A.inv_mem_of_algebraic (x := ⟨x, u⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨φ, q⟩ := (Algebra.linearMap E (def_null_condition l)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap E (def_null_condition l)).injective)
  have en : ∀ b (t : def_null_condition l), (fun k => (φ ((t • conditional_select P i b) k)).1) = (φ t).1 • conditional_select P i b := fun b t => funext fun k => by
    have : conditional_select P i b k ∈ A := show ∑ j, i (P k j) * ack_monotone_add l (b j) ∈ A from sum_mem fun j _ =>
      A.mul_mem (Algebra.subset_adjoin (Set.mem_range_self _)) (A.algebraMap_mem _)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ t).1]
    exact congrArg Subtype.val (linear_map_mul_compat φ ⟨_, this⟩ t)
  have k : ∀ w ∈ Submodule.span (def_null_condition l) (conditional_select P i '' (V : Set _)), ∀ t : def_null_condition l, (fun k => (φ ((t • w) k)).1) ∈ V.map (conditional_select P i) := fun w u => by
    induction u using Submodule.span_induction with
    | mem w u => exact fun t => by obtain ⟨v, u, rfl⟩ := u; rw [en]; exact h.lift_matrix_invariance s (φ t).2 _ ⟨v, u, rfl⟩
    | zero => exact fun t => by simp only [smul_zero, Pi.zero_apply, map_zero]; exact zero_mem _
    | add x y _ _ p q => exact fun t => by simp only [smul_add, Pi.add_apply, map_add]; exact add_mem (p t) (q t)
    | smul c x _ p => exact fun t => by rw [smul_smul]; exact p _
  obtain ⟨v, u, r⟩ := k _ m 1
  rw [en, show φ 1 = 1 from LinearMap.congr_fun q 1, OneMemClass.coe_one, one_smul, ← sub_eq_zero, ← map_sub, t.ker, mulVec_sub,
    sub_eq_zero] at r
  exact r ▸ invariant_subspace_from_rational_scalars (fun X c => (h.exists_commute.ge (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c)).elim fun f q => q ▸ s f) t.c v u
theorem lift (t : shift_le_x P i ε) {w} (u : ∀ k, w k ∈ Submodule.span ℚ_[l] (Set.range i)) (v : e.map i *ᵥ w = w) :
    ∃ b, ε *ᵥ b = b ∧ conditional_select P i b = w := by
  obtain ⟨b, -, q⟩ : w ∈ (⊤ : is_symplectic_form D.n ℚ_[l]).map (conditional_select P i) := by
    rw [← v, pi_eq_sum_univ' w, mulVec_sum]
    refine sum_mem fun k _ => ?_
    rw [mulVec_smul, ← single_embedding_idempotent, ← vector_map_field_hom (ack_monotone_add l), ← h.iInf_mem_x]
    exact h.lift_matrix_invariance (V := ⊤) (fun _ _ _ => trivial) (Algebra.span_le_adjoin _ _ (u k)) _ ⟨_, trivial, rfl⟩
  exact ⟨ε *ᵥ b, by rw [mulVec_mulVec, t.id], (t.span_implies b).trans q⟩
theorem fiber_norm_scaling (u : a ∈ top_divides_y0 D.L V) : conditional_select P i a ∈ top_divides_y0 D₀.L (Submodule.span (def_null_condition l) (conditional_select P i '' (V : Set _))) :=
  predicate_iff.2 ((Submodule.span_le (p := (Submodule.span (def_null_condition l) (conditional_select P i '' (V : Set _))).comap (ad D₀.L _ (conditional_select P i a)).mulVecLin)).2
    fun _ ⟨v, w, q⟩ => Submodule.subset_span ⟨_, predicate_iff.1 u v w, q ▸ h.commutator_x a v⟩)
theorem filter_add_step (computable_pred_nat_le_computable_function_closure_5 : idempotent_integrality_condition) (t : shift_le_x P i ε) (d : is_ad_invariant D₀.L (LinearMap.range (e.map i).mulVecLin)) : transcendental_witness D ε := by
  refine ⟨⟨t.id, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 t.c, ⟨fun z => d.1.1 (eq_bot_iff.2 fun _ ⟨x, q⟩ => q ▸ h.top (N := ⊥) (fun b => (t.ker b).2 (z.le ⟨b, rfl⟩)) x),
    top_contains_X.2 fun x _ ⟨b, q⟩ => ⟨_, (ad_commutes_with_embed t.c x b).trans (congrArg _ q)⟩⟩, fun V ⟨z, n⟩ le _ ⟨b, q⟩ => ?_⟩,
    computable_pred_nat_le_computable_function_closure_5 F _ ω l ε h.int (central_element_in_submodule_if_generators (fun X c => Submodule.subset_span ⟨X, h.exists_commute.ge (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c), rfl⟩) t.c) t.id⟩
  obtain ⟨η, c, -, r⟩ := existence_of_commuting_projection D.mem n
  obtain ⟨v, u, v0⟩ := (Submodule.ne_bot_iff V).1 z
  refine q ▸ h.mem_open_map_mul t (fun f w m => ?_) ((stabilizer_forces_range_equality (V := Submodule.span (def_null_condition l) (conditional_select P i '' (V : Set _))) h.e_map_i_idempotent.1 h.e_map_i_idempotent.2 d
    ((Submodule.ne_bot_iff _).2 ⟨_, Submodule.subset_span ⟨v, u, rfl⟩,
    fun z => v0 (((idempotent_range_iff_fixed t.id).1 (le u)).symm.trans ((t.ker v).1 z))⟩) (Submodule.span_le.2 fun _ ⟨x, _, q⟩ => ⟨_, q ▸ h.perm_cond_apply x⟩)
    (h.top fun b => h.fiber_norm_scaling (n.ge trivial))).ge ⟨_, h.perm_cond_apply b⟩)
  obtain ⟨x, rfl⟩ := r.ge m
  exact r.le ⟨map_int_poly_to_rat _ (ω f) *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, centralizer_elements_commute_under_action D.mem c (rational_centralizer_maps_to_R (h.gamma_bound_to_self_bound f))]⟩
open Polynomial in
theorem multidim_character_sum (t : shift_le_x P i ε) {i' : F →+* def_null_condition l} (d : ∃ a, ‖i a‖ ≠ ‖i' a‖) (b) : conditional_select P i' (ε *ᵥ b) = 0 := by
  obtain ⟨a, d⟩ := d
  have q : ∀ (j : F →+* def_null_condition l) (Q : ℚ_[l][X]) b, conditional_select P j (aeval (map_int_poly_to_rat ℚ_[l] (ω a)) Q *ᵥ b) = aeval (j a) Q • conditional_select P j b := fun j Q => by
    induction Q using Polynomial.induction_on with
    | C c =>
      exact fun b => by
        rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_smul, algebraMap_smul]
    | add p q u v => exact fun b => by rw [map_add, map_add, add_mulVec, map_add, u, v, add_smul]
    | monomial k c u =>
      exact fun b => by
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, u, h.proj_omega_action, mul_smul]
  have z := (t.ker _).1 ((q i (minpoly _ (i a)) b).trans (by rw [minpoly.aeval, zero_smul]))
  rw [mulVec_mulVec, centralizer_elements_commute_under_action D.mem t.c (Algebra.adjoin_le (Set.singleton_subset_iff.2 (rational_centralizer_maps_to_R (h.gamma_bound_to_self_bound a)))
    (aeval_mem_adjoin_singleton _ _)), ← mulVec_mulVec] at z
  refine (smul_eq_zero.1 ((q i' _ _).symm.trans ((congrArg _ z).trans (map_zero _)))).resolve_left fun r => d ?_
  obtain ⟨σ, s⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) r
  rw [← s, ultrametric_frobenius_embedding.gal_action_preserves_norm]
end e7_structure
end almost_complex_lattice_automorphic.E7
