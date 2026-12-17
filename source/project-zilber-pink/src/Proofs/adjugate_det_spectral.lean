import Proofs.spectral_decomposition_triangular
import Proofs.dual_submodule_transfer
import Proofs.congruence_subgroup_action
import Proofs.galois_analytic_approximation
import Proofs.transcendence_degree_bound_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.spectral_decomposition_core
open Matrix Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
variable {n m k : ℕ} {L : structure_alt_jac n}

section
variable {R S : Type} [CommRing R] [CommRing S]
theorem map_ad_map (f : R →+* S) (x : vec_2 n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem ring_hom_map_matVec_mul (f : R →+* S) (A : algebraic_structure_data_centralizer_adjoin_approximation m n R) (x : vec_2 n R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext (f.map_mulVec A x)
theorem commuting_with_adjugate_implies_property {g : sq_matrix n R} (h : ∀ a : vec_2 n ℤ, g * ad L R (Int.castRingHom R ∘ a) = ad L R (g *ᵥ (Int.castRingHom R ∘ a)) * g) : parabolic_automorphism_structure L g :=
  LinearMap.congr_fun (f := (LinearMap.mulLeft R g).comp (ad_linear_map_simultaneous_diagonalization_lie L R)) (g := (LinearMap.mulRight R g).comp ((ad_linear_map_simultaneous_diagonalization_lie L R).comp g.mulVecLin))
    ((Pi.basisFun R _).ext fun i => by
      rw [Pi.basisFun_apply, show (Pi.single i 1 : vec_2 n R) = Int.castRingHom R ∘ Pi.single i 1 from funext fun j => by
        simp [Pi.single_apply]]
      exact h _)
theorem ad_intertwining_map (f : R →+* S) {g : sq_matrix n R} (h : parabolic_automorphism_structure L g) : parabolic_automorphism_structure L (g.map f) := commuting_with_adjugate_implies_property fun a => by
  have := congrArg (·.map f) (h (Int.castRingHom R ∘ a))
  simp only [Matrix.map_mul, map_ad_map, ring_hom_map_matVec_mul] at this
  rwa [show f ∘ Int.castRingHom R ∘ a = Int.castRingHom S ∘ a from funext fun _ => map_intCast f _] at this
theorem of_commute_condition (f : R →+* S) (i : Function.Injective f) {g : sq_matrix n R} (h : parabolic_automorphism_structure L (g.map f)) : parabolic_automorphism_structure L g := fun x =>
  Matrix.map_injective i (by simpa only [Matrix.map_mul, map_ad_map, ring_hom_map_matVec_mul] using h (f ∘ x))
end

theorem mul_integral_extension_automorphism_2 (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) (B : algebraic_structure_data_centralizer_adjoin_approximation n k ℤ) : map_int_to_rat (A * B) = map_int_to_rat A * map_int_to_rat B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem rat_det_mul (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ) (B : algebraic_structure_data_centralizer_adjoin_approximation n k ℚ) : map_to_real_x (A * B) = map_to_real_x A * map_to_real_x B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem is_unit_mod_p_adic {α : sq_matrix n ℚ} (h : α.rank = n) : IsUnit α.det := (isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1
  (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun ℚ).symm))))
theorem field_property_spectral_decomposition_core (lv : F.theta_abelian_variety_heights) : unit_group_triviality := fun D => by
  refine ⟨fun g ⟨⟨w, e⟩, a⟩ y u v => ?_, fun γ g y u e => congrArg Subtype.val (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_card_le_r lv dvd_rfl u ⟨γ, g⟩ e)⟩
  have d := congrArg det (parabolic_automorphism_structure.transpose_relation a (e ▸ w.mul_inv))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (M_nonsingular D.mem), ← Int.cast_det] at d
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det g).2 (IsUnit.of_mul_eq_one _ (by exact_mod_cast d))
  have z := of_commute_condition (Int.castRingHom ℚ) Int.cast_injective a
  have k : ∀ γ : gl_int D.n, parabolic_automorphism_structure D.L γ.1 → ∀ y ∈ D.X, multiplicative_action_instance γ y ∈ D.X → multiplicative_action_instance γ '' D.X ⊆ D.X := fun γ a y u v =>
    ((isPreconnected_connectedComponentIn.image _ (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y, u, rfl⟩ (Set.forall_mem_image.2 fun _ t => (ad_intertwining_map (Int.castRingHom ℝ) a).special_mu_set (gl_int_to_matrix_R_inv γ).1
        (connectedComponentIn_subset _ _ t))).trans (connectedComponentIn_eq v).ge
  replace v : multiplicative_action_instance γ y ∈ D.X := bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ ▸ v
  exact ⟨γ, good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv ⟨z, (k γ z y u v).antisymm fun x t => ⟨_, k γ⁻¹ (z.action_preserves_membership γ.mul_inv) _ v ((action_inv_right γ y).symm ▸ u) ⟨x, t, rfl⟩,
    action_inv_right γ⁻¹ x⟩⟩, rfl⟩

variable {ℓ : ℕ} [p : Fact ℓ.Prime] {a b : ℤ} {g g' : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ_[ℓ]}
abbrev zeta_eval_triple (ℓ : ℕ) [Fact ℓ.Prime] (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ_[ℓ] := A.map (Int.castRingHom ℚ_[ℓ])
theorem height_one_inv_le_two : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 p.out.one_lt
theorem one_le_pow_2 (j : ℕ) : 0 < ℓ ^ j := pow_pos p.out.pos j
theorem p_adic_valuation_bound_spectral_decomposition_core.mono (h : p_adic_valuation_bound_spectral_decomposition_core ℓ a g) (l : b ≤ a) : p_adic_valuation_bound_spectral_decomposition_core ℓ b g := fun i k => (h i k).trans (zpow_le_zpow_right₀ height_one_inv_le_two.le (neg_le_neg l))
theorem p_adic_valuation_bound_spectral_decomposition_core.add (h : p_adic_valuation_bound_spectral_decomposition_core ℓ a g) (h' : p_adic_valuation_bound_spectral_decomposition_core ℓ a g') : p_adic_valuation_bound_spectral_decomposition_core ℓ a (g + g') := fun i k =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i k) (h' i k))
theorem p_adic_valuation_bound_spectral_decomposition_core.neg_2 (h : p_adic_valuation_bound_spectral_decomposition_core ℓ a g) : p_adic_valuation_bound_spectral_decomposition_core ℓ a (-g) := fun i k => (norm_neg _).trans_le (h i k)
theorem p_adic_valuation_bound_spectral_decomposition_core.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} {s : Finset ι} {f : ι → algebraic_structure_data_centralizer_adjoin_approximation m n ℚ_[ℓ]} (h : ∀ x ∈ s, p_adic_valuation_bound_spectral_decomposition_core ℓ a (f x)) : p_adic_valuation_bound_spectral_decomposition_core ℓ a (∑ x ∈ s, f x) :=
  Finset.sum_induction f _ (fun _ _ => p_adic_valuation_bound_spectral_decomposition_core.add) (fun _ _ => norm_zero.trans_le (by positivity)) h
theorem p_adic_valuation_bound_spectral_decomposition_core.mul {w : algebraic_structure_data_centralizer_adjoin_approximation n k ℚ_[ℓ]} (h : p_adic_valuation_bound_spectral_decomposition_core ℓ a g) (h' : p_adic_valuation_bound_spectral_decomposition_core ℓ b w) : p_adic_valuation_bound_spectral_decomposition_core ℓ (a + b) (g * w) := fun i k => by
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul, neg_add, zpow_add₀ (one_pos.trans height_one_inv_le_two).ne']
  exact mul_le_mul (h i j) (h' j k) (norm_nonneg _) (by positivity)
theorem p_adic_valuation_bound_spectral_decomposition_core.smul (h : p_adic_valuation_bound_spectral_decomposition_core ℓ a g) (b : ℤ) : p_adic_valuation_bound_spectral_decomposition_core ℓ (b + a) ((ℓ : ℚ_[ℓ]) ^ b • g) := fun i k => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_zpow, neg_add, zpow_add₀ (one_pos.trans height_one_inv_le_two).ne']
  exact mul_le_mul_of_nonneg_left (h i k) (by positivity)
theorem valuation_of_integer_matrix (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) : p_adic_valuation_bound_spectral_decomposition_core ℓ 0 (zeta_eval_triple ℓ A) := fun i k => (Padic.norm_int_le_one _).trans_eq (by simp)
theorem congruent_iff_valuation_diff {A B : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ} {j : ℕ} : congruent_mod_n (ℓ ^ j) A B ↔ p_adic_valuation_bound_spectral_decomposition_core ℓ j (zeta_eval_triple ℓ A - zeta_eval_triple ℓ B) := forall₂_congr fun i k => by
  rw [Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd, Matrix.sub_apply, Int.cast_sub]
  rfl
theorem p_adic_valuation_bound_spectral_decomposition_core.fin_enum_to_poly_ring {c : ℤ} {g : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ_[ℓ]} (h : p_adic_valuation_bound_spectral_decomposition_core ℓ c g) (x : vec_2 n ℚ_[ℓ]) : ‖g *ᵥ x‖ ≤ (ℓ : ℝ) ^ (-c) * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
      (norm_mul _ _).trans_le (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) (by positivity))
theorem valuation_rational_scaling {A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ} {α : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ} {e : ℕ} (h : map_int_to_rat A = (ℓ ^ e : ℚ) • α) :
    zeta_eval_triple ℓ A = (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α.map (Rat.castHom ℚ_[ℓ]) := Matrix.ext fun i j => by
  simpa using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun₂ h i j)
theorem to_transfer_data : Tendsto (fun j : ℕ => (ℓ : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
  simp only [_root_.zpow_neg, zpow_natCast]
  exact (tendsto_pow_atTop_atTop_of_one_lt (height_one_inv_le_two (ℓ := ℓ))).inv_tendsto_atTop
theorem valuation_sequence_tends_to_zero {x : ℕ → algebraic_structure_data_centralizer_adjoin_approximation m n ℚ_[ℓ]} (h : ∀ j : ℕ, p_adic_valuation_bound_spectral_decomposition_core ℓ j (x j)) : Tendsto x atTop (𝓝 0) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => squeeze_zero_norm (fun j => h j i k) to_transfer_data
theorem eventually_neg_valuation (g : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ_[ℓ]) : ∀ᶠ c : ℕ in atTop, p_adic_valuation_bound_spectral_decomposition_core ℓ (-c) g := eventually_all.2 fun i => eventually_all.2 fun k => by
  simpa only [neg_neg, zpow_natCast] using (tendsto_pow_atTop_atTop_of_one_lt (height_one_inv_le_two (ℓ := ℓ))).eventually_ge_atTop ‖g i k‖
variable {u u' : ℕ → sq_matrix n ℤ} {h h' : sq_matrix n ℚ_[ℓ]}
theorem cauchy_error_valuation (t : structure_good_function ℓ u h) (j : ℕ) : p_adic_valuation_bound_spectral_decomposition_core ℓ j (h - zeta_eval_triple ℓ (u (ℓ ^ j))) := t j
theorem cauchy_sequence_converges_spectral_decomposition_core (t : structure_good_function ℓ u h) : Tendsto (fun j => zeta_eval_triple ℓ (u (ℓ ^ j))) atTop (𝓝 h) := by
  simpa using (valuation_sequence_tends_to_zero (cauchy_error_valuation t)).const_sub h
theorem convergence_from_compatibility (c : approx_sequence u) : ∃! h, structure_good_function ℓ u h := by
  have d : ∀ j j' : ℕ, j ≤ j' → p_adic_valuation_bound_spectral_decomposition_core ℓ j (zeta_eval_triple ℓ (u (ℓ ^ j')) - zeta_eval_triple ℓ (u (ℓ ^ j))) := fun j j' l =>
    congruent_iff_valuation_diff.1 (relation_M_symmetric (c _ _ (one_le_pow_2 j') (pow_dvd_pow ℓ l)))
  choose h t using fun i k => cauchySeq_tendsto_of_complete (u := fun j => (u (ℓ ^ j) i k : ℚ_[ℓ])) (cauchySeq_of_le_tendsto_0' _
    (fun j j' l => (dist_eq_norm' _ _).trans_le (d j j' l i k)) to_transfer_data)
  exact existsUnique_of_exists_of_unique ⟨of h, fun j i k => le_of_tendsto ((t i k).sub_const _).norm
    ((eventually_ge_atTop j).mono fun j' l => d j j' l i k)⟩ fun _ _ a b => tendsto_nhds_unique (cauchy_sequence_converges_spectral_decomposition_core a) (cauchy_sequence_converges_spectral_decomposition_core b)
theorem padic_matrix_one_map : zeta_eval_triple ℓ (1 : sq_matrix n ℤ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem cauchy_limit_valuation_nonneg (t : structure_good_function ℓ u h) : p_adic_valuation_bound_spectral_decomposition_core ℓ 0 h := by
  have := (cauchy_error_valuation t 0).add (valuation_of_integer_matrix (u (ℓ ^ 0)))
  rwa [sub_add_cancel] at this
theorem cauchy_unit_valuation (t : structure_good_function ℓ u h) {j : ℕ} (c : congruent_mod_n (ℓ ^ j) (u (ℓ ^ j)) 1) : p_adic_valuation_bound_spectral_decomposition_core ℓ j (h - 1) := by
  have := (cauchy_error_valuation t j).add (congruent_iff_valuation_diff.1 c)
  rwa [sub_add_sub_cancel, padic_matrix_one_map] at this
theorem p_adic_seq_mul (t : structure_good_function ℓ u h) (t' : structure_good_function ℓ u' h') : structure_good_function ℓ (fun N => u' N * u N) (h' * h) := fun j => by
  have := (((cauchy_error_valuation t' j).mul (cauchy_limit_valuation_nonneg t)).mono (add_zero _).ge).add (((valuation_of_integer_matrix (u' (ℓ ^ j))).mul (cauchy_error_valuation t j)).mono (zero_add _).ge)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel, ← Matrix.map_mul] at this
  exact this
theorem ultralimit_unique {v : ℕ → sq_matrix m ℤ} {w : sq_matrix m ℚ_[ℓ]} {A B : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ} (t : structure_good_function ℓ u h) (t' : structure_good_function ℓ v w)
    (c : ∀ N, 0 < N → congruent_mod_n N (v N * A) (B * u N)) : w * zeta_eval_triple ℓ A = zeta_eval_triple ℓ B * h := sub_eq_zero.1 (tendsto_nhds_unique
  (((Continuous.tendsto (f := fun q : sq_matrix m ℚ_[ℓ] × sq_matrix n ℚ_[ℓ] => q.1 * zeta_eval_triple ℓ A - zeta_eval_triple ℓ B * q.2) (by fun_prop) (w, h)).comp
    ((cauchy_sequence_converges_spectral_decomposition_core t').prodMk_nhds (cauchy_sequence_converges_spectral_decomposition_core t)))) (valuation_sequence_tends_to_zero fun j => by
      have := congruent_iff_valuation_diff.1 (c _ (one_le_pow_2 (ℓ := ℓ) j))
      simp only [Matrix.map_mul] at this
      exact this))
theorem p_adic_seq_one (c : ∀ N, 0 < N → congruent_mod_n N (u N) 1) : structure_good_function ℓ u 1 := fun j => by
  have := congruent_iff_valuation_diff.1 (relation_M_symmetric (c _ (one_le_pow_2 (ℓ := ℓ) j)))
  rw [padic_matrix_one_map] at this
  exact this

theorem ring_iso_preserves_ratios {ι : Type} {x : ι → ℂ} (x0 : x ≠ 0) {σ : ℂ ≃+* ℂ} (f : ∀ i j, σ (x i / x j) = x i / x j) : valid_params_probabilistic_independence_bounds x fun i => σ (x i) := by
  obtain ⟨j, (a : x j ≠ 0)⟩ := Function.ne_iff.1 x0
  have b := (map_ne_zero σ).2 a
  exact ⟨σ (x j) / x j, div_ne_zero b a, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← f, map_div₀, div_mul_cancel₀ _ b]⟩
theorem six_zero_instance (lv : F.theta_abelian_variety_heights) (mk_indexed_function : ring_homomorphism_properties) (S : zeta_measure_structure) : ring_structure_axiom S := fun D ℓ _ y m => by
  classical
  generalize S.C D = C
  have co : ∀ {σ u}, C.is_Galois_equivariant_pair σ y y u → approx_sequence u := fun t => (C.wf _ _ _ _ t).2.2.2.1
  refine ⟨fun σ u t => ⟨convergence_from_compatibility (co t), fun u' t' N q => ?_⟩, fun M q => ?_, fun s => ⟨⟨⟨C.t_pow_r_eq ℓ s y, ?_⟩, .refl ℂ, fun _ => 1, fun _ _ => rfl,
    (C.one y m _ _).2 ⟨1, one_mem _, (bounded_lattice_approximation.gl_rep_one y).symm, fun _ _ => congruent_mod_N_refl⟩, p_adic_seq_one fun _ _ => congruent_mod_N_refl⟩, rfl, ?_⟩⟩
  · obtain ⟨w, a, b⟩ := C.inv _ _ _ _ t
    obtain ⟨γ, c, d, e⟩ := (C.one y m _ _).1 (σ.symm_trans_self ▸ C.mul _ _ _ _ _ _ _ a t')
    obtain rfl := (field_property_spectral_decomposition_core lv D).2 γ c y m d.symm
    have t1 := approx_cong_mul (e N q) (congruent_mod_N_refl (A := u N))
    have t2 := approx_cong_mul (congruent_mod_N_refl (A := u' N)) (b N q)
    simp only [Units.val_one, one_mul, mul_one, mul_assoc] at t1 t2
    exact relation_M_transitive (relation_M_symmetric t1) t2
  · have q' : 0 < 3 * M := by omega
    have B := (C.base _ q' (dvd_mul_right 3 M)).1
    refine ⟨insert (C.ζ (3 * M)) (Finset.univ.image fun p : _ × _ => C.θ (3 * M) y p.1 / C.θ (3 * M) y p.2), fun σ f => ?_⟩
    obtain ⟨a, b⟩ := C.ex _ σ q' (dvd_mul_right 3 M) (f _ (Finset.mem_insert_self _ _))
    obtain ⟨y', u, c, d⟩ := a y m
    obtain ⟨γ, i, rfl⟩ := (B.sep y m y' (b _ _ _ c d).2.1).1 (derivation_basis_structure.relation_trans_bounded_dependence_structure (ring_iso_preserves_ratios (B.model.ne y m) fun i j =>
      f _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))) (b _ _ _ c d).2.2)
    have e := ((zero_ring_subsingleton D (transfer_from_class C) _ _ _ _ c).2.2.1 _ (inv_mem (set_antitone_in_M (dvd_mul_right 3 M) i))).1
    rw [action_inv_right] at e
    exact ⟨_, e, relation_M_transitive (co e _ _ q' (dvd_mul_left M 3)) (approx_cong_of_dvd (dvd_mul_left M 3)
      (by simpa using approx_cong_mul (((lv D _).1 _).1 (inv_mem i)).2 d))⟩
  · rintro _ _ ⟨σ, u, a, b, c⟩ ⟨σ', u', a', b', c'⟩
    exact ⟨_, _, fun z i => (congrArg σ (a' z i)).trans (a z i), C.mul _ _ _ _ _ _ _ b' b, p_adic_seq_mul c' c⟩
  · rintro g ⟨σ, u, a, b, c⟩
    obtain ⟨w, d, e⟩ := C.inv _ _ _ _ b
    obtain ⟨g', f, -⟩ := convergence_from_compatibility (ℓ := ℓ) (co d)
    have o := (convergence_from_compatibility ((co d).mul (co b))).unique (p_adic_seq_mul c f) (p_adic_seq_one e)
    refine ⟨⟨IsUnit.of_mul_eq_one_right _ o, commuting_with_adjugate_implies_property fun x => sub_eq_zero.1 (tendsto_nhds_unique ((Continuous.tendsto
      (f := fun q : sq_matrix D.n ℚ_[ℓ] => q * ad D.L _ (Int.castRingHom _ ∘ x) - ad D.L _ (q *ᵥ (Int.castRingHom _ ∘ x)) * q)
        (by unfold ad; fun_prop) g).comp (cauchy_sequence_converges_spectral_decomposition_core c)) (valuation_sequence_tends_to_zero fun j => by
          have := congruent_iff_valuation_diff.1 ((C.wf _ _ _ _ b).2.2.2.2 _ (one_le_pow_2 (ℓ := ℓ) j) x).1
          simp only [Matrix.map_mul, map_ad_map, ring_hom_map_matVec_mul] at this
          exact this))⟩, cauchy_limit_valuation_nonneg c,
      ⟨g', ⟨_, _, fun z i => σ.symm_apply_eq.2 (a z i).symm, d, f⟩, o⟩, fun x i => ?_⟩
    obtain ⟨r, A, -, height_zero_real, j, -⟩ := exists_common_denominator_for_two_vectors x x
    have := ultralimit_unique (A := replicateCol (Fin 1) A) (B := replicateCol (Fin 1) A) (p_adic_seq_one (u := fun _ => 1) fun _ _ => congruent_mod_N_refl) c fun N q k _ => by
      rw [Matrix.mul_one]
      refine mk_indexed_function D C σ y u b A ?_ N k q
      rw [j, show int_to_rat_coe ((r : ℚ) • x) = (r : ℝ) • int_to_rat_coe x from funext fun _ => by simp [int_to_rat_coe], mulVec_smul, show _ *ᵥ int_to_rat_coe x = 0 from i, smul_zero]
    have z : (r : ℚ_[ℓ]) • (fun i => (x i : ℚ_[ℓ])) = fun i => (A i : ℚ_[ℓ]) := funext fun k => by
      simpa [cast_vec_int_to_rat] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun j k).symm
    refine smul_right_injective _ (Nat.cast_ne_zero.2 height_zero_real.ne' : (r : ℚ_[ℓ]) ≠ 0) ?_
    simp only [← mulVec_smul, z]
    rw [Matrix.mul_one] at this
    exact funext fun k => congrFun₂ this k 0

end almost_complex_lattice_automorphic.spectral_decomposition_core
