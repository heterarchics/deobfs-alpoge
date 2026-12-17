import Proofs.valuation_transfer_conjugation
import Proofs.congruence_adic_completion
import Proofs.teichmuller_power_series_lift
import Proofs.adic_completion_expansion

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.general_block_matrix
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound renaming_disjoint_prop structure_main_conditions local_data_structure_local_embedding_approximation_2)

theorem mem_open_map_mul {n l m : ℕ} {H : frobenius_lift_framework.graded_structure n l} {μ} {A : Type} [CommRing A] (G : filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition.hypothesis_structure_nonzero_weights H μ A) {Γ c Γ' c' X : sq_matrix n A} {q r t : A} {u v : Fin m → A}
    {Y : Fin m → vec_2 n A} (lw : Fin m → Fin n) (hl : ∀ j, H.wt (lw j) ⬝ᵥ μ < 0) (global_lift_condition : IsUnit (of fun i j => Y i (lw j)).det)
    (h1 : Γ' + Γ * X = ad H.L A (∑ j, u j • Y j) * Γ) (h2 : c' + c * t • X = ad H.L A (∑ j, v j • Y j) * c) (h : q • Γ = r • c)
    (f : strict_weight_vanishing H μ Γ) (f1 : strict_weight_vanishing H μ Γ') (f2 : strict_weight_vanishing H μ c') (un : IsUnit (q • Γ).det) : t • u = v ∧ q • t • Γ' = r • c' := by
  have E : ad H.L A (∑ j, (t • u - v) j • Y j) * q • Γ = q • t • Γ' - r • c' := by
    have : ∑ j, (t • u - v) j • Y j = t • ∑ j, u j • Y j - ∑ j, v j • Y j := by
      simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_assoc]
    rw [this, L.ad_subtractive_simultaneous_diagonalization_lie, L.ad_smul_linear_bilinear_symplectic_bounds, sub_mul, smul_mul_assoc, mul_smul_comm, ← h1, h, mul_smul_comm, ← h2, smul_add r, ← smul_mul_assoc, ← h]
    simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_comm t q]
    abel
  have F : strict_weight_vanishing H μ (q • t • Γ' - r • c') := fun i j k => by simp [f1 i j k, f2 i j k]
  rw [← E] at F
  have s := G.e2_matrix_product (iff_nonneg.1 (cancel_2 (fun i j k => by simp [f i j k]) un.isRegular F))
  have z : t • u - v = 0 := vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 global_lift_condition) (Eq.trans (funext fun j => by_contra fun k =>
    (hl j).not_ge (s (lw j) fun z => k ((Finset.sum_apply _ _ _).symm.trans z))) (zero_vecMul _).symm)
  rw [z] at E
  exact ⟨sub_eq_zero.1 z, sub_eq_zero.1 (E.symm.trans (by simp [L.ad_zero_simultaneous_diagonalization_lie]))⟩
def derivation_to_semi_linear_map {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (d : Derivation R A A) : jacobian_criterion_structure A :=
  .mk' d.toLinearMap.toAddMonoidHom.toIntLinearMap d.leibniz
theorem good_filter {n l m : ℕ} {H : frobenius_lift_framework.graded_structure n l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R] (s : A →+* B) (x : R →+* A) (u : Fin m → A)
    (Y : Fin m → vec_2 n R) : (ad H.L A (∑ j, u j • fun r => x (Y j r))).map s = ad H.L B (∑ j, s (u j) • fun r => s.comp x (Y j r)) :=
  (map_ad_map s _).symm.trans (congrArg _ (funext fun r => by simp [Finset.sum_apply]))
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L N k : ℕ} {a a' : partition_data e L}
  {S B A : Type} [CommRing S] [CommRing B] [CommRing A] {𝓗 : Set (sq_matrix D.n ℚ)} (ι : a.R →+* B) (ι' : a'.R →+* B) {ω : B} {ζ : e.w.V} (c : sq_matrix e.s.N B)
  (x : a.R →+* S) (x' : a'.R →+* S) (Γ : sq_matrix e.s.N S)
theorem shifted_value {g : sq_matrix e.s.N A} : matrix_degree_bounded.strict_weight_vanishing g ↔ strict_weight_vanishing e.H e.μ g := forall₂_congr fun i j => imp_congr_left (by
  have := e.hH.2.2 i
  have := e.hH.2.2 j
  rw [Fin.lt_def]
  omega)
theorem error_bound_for_injective_evaluation (m : a ∈ e.𝒜 L) (h : p_adic_complete_regular p S) (δ : jacobian_criterion_structure S) (f) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  have := h.2
  let ⟨_, l⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e m
  weight_decomposition_data.frame_structure_pade_approximation_main.error_bound_for_injective_evaluation (modulus_exponent_shifted.lift_trivial_congruence e m l).etale_and_subring (Ideal.mem_span_singleton_self (p : S)) (δ := δ.toLinearMap.toAddMonoidHom.comp x)
    (fun f g => (congrArg δ (map_mul x f g)).trans (δ.leibniz _ _)) a.dt f
variable (N k) in
def triple_nesting_nilpotent (s : S →+* A) (β : B →+* A) : Prop := s.comp x = β.comp ι ∧ s.comp x' = β.comp ι' ∧
  (p : A) ^ k • Γ.map s = (p : A) ^ N • c.map β ∧ IsUnit (p : A) ∧ IsUnit (s Γ.det)
variable {ι ι' c x x' Γ}
theorem approximate_function (T : structure_main_conditions a a' 𝓗 B ι ι' ω ζ k c) (G : filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition.hypothesis_structure_nonzero_weights e.H e.μ a.R) (m : a ∈ e.𝒜 L) (m' : a' ∈ e.𝒜 L) (h : p_adic_complete_regular p S) (f : strict_weight_vanishing e.H e.μ Γ)
    (g : filtration_structure_filtration_weight_decomposition a a' x x' Γ) (δ : jacobian_criterion_structure S) (i) (t : ∀ j, δ (x (a.t j)) = if i = j then 1 else 0) {s : S →+* A} {β}
    (o : triple_nesting_nilpotent N k ι ι' c x x' Γ s β) : ∃ (j : ℕ) (d : jacobian_criterion_structure B), triple_nesting_nilpotent N k ι ι' c x x' Γ (dual_rep s (p ^ j) δ) (dual_rep β 1 d) := by
  obtain ⟨j, d, d1, d2, d3⟩ := T.shift_deriv i
  obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le, n0_mul_pow_three_le_no⟩ := o
  have h1 := congrArg s.mapMatrix (g (.id _) (.id _) δ)
  have h2 := congrArg β.mapMatrix d3
  rw [← e.hH.2.1, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds] at h2
  simp only [p_adic_data_structure.prod_pow_units, t, map_add, map_mul, RingHom.mapMatrix_apply, good_filter, base_case_zero_index, ← one_le_two_pow_nat] at h1 h2
  simp only [apply_ite s, map_one, map_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, one_le_I_one] at h1
  rw [← map_ad_map] at h2
  have global_lift_condition := a'.global_lift_condition.map (s.comp x')
  rw [RingHom.map_det] at global_lift_condition
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := mem_open_map_mul (G.map (β.comp ι)) (Y := fun j r => s.comp x' (a'.A j r)) (fun j => (e.s.low j).1) (fun j => by
      have := e.hH.2.2 (e.s.low j).1
      rw [(e.s.low j).2] at this
      simp at this
      omega) global_lift_condition h1 h2 positive_definite_preserved_by (quotient_ker_map_first f s) (fun i j l => by simp [f i j l])
    (fun i j l => by simp [shifted_value.1 T.lie.1 i j l]) (by
      rw [det_smul]
      rw [RingHom.map_det] at n0_mul_pow_three_le_no
      exact ((k_times_Co_le.pow _).pow _).mul n0_mul_pow_three_le_no)
  have q_bracket_bound := RingHom.congr_fun one_le_I_one
  have pm_identity := RingHom.congr_fun one_le_two_pow_nat
  have ev_negation_identity := congrFun matrix_right_inverse
  simp only [RingHom.comp_apply, Pi.smul_apply, smul_eq_mul] at q_bracket_bound pm_identity ev_negation_identity
  refine ⟨j, d, RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_, RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_,
    Matrix.ext fun u v => TrivSqZeroExt.ext ?_ ?_, TrivSqZeroExt.isUnit_iff_isUnit_fst.2 k_times_Co_le,
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by rwa [f_eq_h_of_f])⟩
  · simp [f_eq_h_of_f, q_bracket_bound]
  · simp [derivation_ext_snd, error_bound_for_injective_evaluation x m h δ r, t, d1, q_bracket_bound]
  · simp [f_eq_h_of_f, pm_identity]
  · simp only [RingHom.comp_apply, derivation_ext_snd, error_bound_for_injective_evaluation x' m' h δ r, d2 r, map_sum, map_mul, Finset.mul_sum, ← mul_assoc, pm_identity, ev_negation_identity, one_mul, mul_comm]
  · simpa [f_eq_h_of_f] using congrFun₂ positive_definite_preserved_by u v
  · simpa [f_eq_h_of_f, derivation_ext_snd] using congrFun₂ matrix_left_inverse u v
open MvPowerSeries in
theorem global_root_family_existence_instance (leaf_2 : loc_global_hypotheses) : orbit_covered_by_translates := fun D 𝒞 g _ => (lift_preserves_property_probabilistic_independence_bounds g.hH.1).imp fun c h => ⟨h.1, by
  rintro p _ e rfl l M countable_mv_polynomial a m a' m' N κ
  have := (e.full_system_cond.phi _ a m).1
  have := a.exists_compl_x
  have := affine_set a.list_to_fin_function
  have := (e.w.V.subtype.comp e.ι).charZero
  by_cases n : ∃ α₀, p_adic_approximation_p_adic_valuation_galois_2 (3 * M) (semiconj_map p α₀) κ
  swap
  · exact ⟨1, one_ne_zero, fun α _ _ _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim⟩
  obtain ⟨α₀, g⟩ := n
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.full_system_cond.tg M countable_mv_polynomial a m a' m' (2 * N) False α₀
  obtain ⟨P, P0, hP⟩ := poly_eval_comp ι (Sum.elim (ι' ∘ a'.t) fun l : _ × _ => c l.1 l.2) (Sum.elim 1 fun _ => p ^ k) (Sum.elim 1 fun _ => p ^ (2 * N))
    (Sum.rec (fun _ => one_ne_zero) fun _ => (a.list_to_fin_function.pow k).ne_zero)
    (Sum.rec (fun l => (T.alg _ (.inl ⟨l, rfl⟩)).1) fun l => (T.alg _ (.inr ⟨l.1, l.2, rfl⟩)).1)
  refine ⟨P, P0, fun α y x x' Γ ht f fl ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := exists_factor_gamma (k := k) t
  obtain ⟨z, -, integer_matrix_one, total_scale, rfl⟩ := (T.special_mu_set _ _ c').2 ⟨α, (zmod_char_group_homomorphism (height_module_rank_nonneg countable_mv_polynomial) g).2 ⟨t1, t2, False.elim⟩, y, E, E', o, o', c1⟩
  have b : triple_nesting_nilpotent (2 * N) k ι ι' c x x' Γ (e.w.V.subtype.comp (e.ι.comp constantCoeff)) (e.w.V.subtype.comp z) :=
    ⟨congrArg e.w.V.subtype.comp integer_matrix_one.symm, congrArg e.w.V.subtype.comp total_scale.symm, c2.symm, (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero).isUnit,
      by rw [RingHom.map_det]; exact is_unit_mod_p_adic o' t1 t⟩
  have v := @adic_complete_add_hom_zero e.W _ (Fin e.s.m) _ _ (fun u => ∀ (A : Type) [CommRing A] (s : _ →+* A) β, triple_nesting_nilpotent (2 * N) k ι ι' c x x' Γ s β → s u = 0)
    (fun u h => Subtype.ext (Subtype.ext (h ℂ _ _ b))) fun u i hu A _ s β o => by
    obtain ⟨j, d, o'⟩ := approximate_function T ((h.2 p _ hasDerivAt_product_scaled l (modulus_exponent_shifted.power_bounds e.toapprox_condition_A)).2 _ _ a.exists_compl_x (Ideal.mem_span_singleton_self _)) m m'
      (p_adic_quotient_completion.pad_prefix (leaf_2.2 p e.toLoc).2.1) f fl (derivation_to_semi_linear_map (pderiv i)) i (fun j => by
        obtain ⟨c, h⟩ := ht j
        show pderiv i _ = _
        simp [h, pderiv_X, Pi.single_apply, eq_comm]) o
    exact (o.2.2.2.1.pow j).mul_right_eq_zero.1 ((derivation_ext_snd s _ (derivation_to_semi_linear_map (pderiv i)) u).symm.trans (congrArg TrivSqZeroExt.snd (hu _ _ _ o')))
  refine ⟨fun i => v fun A _ s β o => ?_, fun i j => v fun A _ s β o => ?_⟩ <;> rw [Polynomial.hom_eval₂, o.1]
  · exact hP (.inl i) A β _ (congrArg _ (RingHom.congr_fun o.2.1 _))
  · exact hP (.inr (i, j)) A β _ (by simpa using congrFun₂ o.2.2.1 i j)⟩

end almost_complex_lattice_automorphic.pade_approximation_main.general_block_matrix
