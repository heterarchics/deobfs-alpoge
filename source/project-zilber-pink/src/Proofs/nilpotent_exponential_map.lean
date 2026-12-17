import Proofs.baker_campbell_nilpotent
import Proofs.semisimple_eigenspace

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
open Matrix Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.p_adic_complete_regular
variable {r : ℕ} [Fact r.Prime] {D : data_bundle_almost_complex_lattice_automorphic} {Z : vec_2 D.n ℚ_[r]}

theorem commutator_in_submonoid {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[r] 𝔸] {G : Submonoid 𝔸} {X Y : 𝔸} (b : shift_le_out G) (h : topologically_nilpotent_approx r G X) (h' : topologically_nilpotent_approx r G Y) :
    topologically_nilpotent_approx r G (X * Y - Y * X) := by
  choose k matrix_right_inverse a a1 a2 using fun i : ℕ => ((eventually_ge_atTop i).and (h (1 / (i + 1)) Nat.one_div_pos_of_nat)).exists
  choose g g1 g2 eta2_over_eta3_cubed using fun i => (b _ (a1 i)).2
  have ta : Tendsto a atTop (𝓝 X) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun i => (a2 i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have tg : Tendsto g atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun i => ‖(r : ℚ_[r]) ^ k i • a i‖)
    (fun _ => norm_nonneg _) (fun i => by
      rw [← g2 i, add_mul, one_mul, sub_add_cancel_left, norm_neg]; exact fiber_norm_scaling (b _ (g1 i)).1 _)
    (by simpa using (((l_pow_tendsto_zero (l := r)).comp (tendsto_atTop_mono matrix_right_inverse tendsto_id)).smul ta).norm))
  refine topologically_nilpotent_approx.root_map_closed_map.mem_of_tendsto (mul_one (X * Y - Y * X) ▸ ((ta.mul_const Y).sub (ta.const_mul Y)).mul tg) (.of_forall fun i => ?_)
  have := (p_adic_complete_regular.tangent_space_def r G).smul_mem ((r : ℚ_[r]) ^ k i)⁻¹ ((p_adic_complete_regular.tangent_space_def r G).sub_mem (h'.conj b (a1 i) (g1 i) (g2 i)) h')
  rwa [show (1 + (r : ℚ_[r]) ^ k i • a i) * Y * g i - Y = (r : ℚ_[r]) ^ k i • ((a i * Y - Y * a i) * g i) by
    rw [← smul_mul_assoc, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    linear_combination (norm := noncomm_ring) Y * g2 i, inv_smul_smul₀ (pow_ne_zero _ p_adic_prime_nonzero)] at this
theorem exp_continuous_path (h : IsNilpotent (ad D.L ℚ_[r] Z)) : ∃ a : ℚ_[r] → sq_matrix D.n ℚ_[r], Continuous a ∧ a 0 = ad D.L _ Z ∧
    ∀ t, root_group_element D (t • Z) = 1 + t • a t := by
  obtain ⟨N, e⟩ := h
  refine ⟨fun t => ∑ m ∈ Finset.range (N + 1), t ^ m • ((m + 1).factorial : ℚ)⁻¹ • ad D.L _ Z ^ (m + 1), by fun_prop,
    by simp [Finset.sum_range_succ'], fun t => ?_⟩
  rw [root_group_element, ad_smul_linear_bilinear_symplectic_bounds, IsNilpotent.exp_eq_sum (k := N + 2) (by rw [smul_pow, pow_add _ N, pow_add _ N, e, zero_mul, smul_zero]),
    Finset.sum_range_succ', add_comm, Finset.smul_sum]
  exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun m _ => by rw [smul_pow, smul_comm, smul_smul t, pow_succ' t])
theorem exp_inverse_product (h : IsNilpotent (ad D.L ℚ_[r] Z)) : root_group_element D Z * root_group_element D (-Z) = 1 := by rw [root_group_element, root_group_element, ad_negation_simultaneous_diagonalization_lie]; exact h.exp_mul_exp_neg_self
theorem scalar_nilpotent_ad (h : IsNilpotent (ad D.L ℚ_[r] Z)) (t : ℚ_[r]) : IsNilpotent (ad D.L _ (t • Z)) := ad_smul_linear_bilinear_symplectic_bounds t Z ▸ h.smul t
def exp_to_GL (h : IsNilpotent (ad D.L ℚ_[r] Z)) (t : ℚ_[r]) : GL (Fin D.n) ℚ_[r] :=
  ⟨root_group_element D (t • Z), root_group_element D (-(t • Z)), exp_inverse_product (scalar_nilpotent_ad h t), mul_eq_one_comm.1 (exp_inverse_product (scalar_nilpotent_ad h t))⟩
theorem exp_to_GL_continuous (h : IsNilpotent (ad D.L ℚ_[r] Z)) : Continuous (exp_to_GL h) ∧ exp_to_GL h 0 = 1 := by
  obtain ⟨a, c, -, e⟩ := exp_continuous_path h
  have : Continuous fun t : ℚ_[r] => root_group_element D (t • Z) := by simp only [e]; fun_prop
  exact ⟨Units.continuous_iff.2 ⟨this, (this.comp continuous_neg).congr fun t => congrArg (root_group_element D) (neg_smul t Z)⟩,
    Units.ext ((e 0).trans (by simp))⟩

theorem cocycle_ray_open : embedding_continuity := by
  intro D r _ S N hN combined_gauge_map
  let G : Submonoid (sq_matrix D.n ℚ_[r]) :=
    { carrier := {g | parabolic_automorphism_structure D.L g ∧ (g ∈ S ∧ ‖g‖ ≤ 1) ∧ ∃ g', (g' ∈ S ∧ ‖g'‖ ≤ 1) ∧ g * g' = 1}
      one_mem' := ⟨fun x => by simp, ⟨one_mem _, sum_cubic_bound⟩, 1, ⟨one_mem _, sum_cubic_bound⟩, mul_one 1⟩
      mul_mem' := fun {g k} ⟨a, b, g', c, d⟩ ⟨a', b', k', c', d'⟩ => ⟨a.mul a', ⟨mul_mem b.1 b'.1, (coordinate_cell b.2 _).trans b'.2⟩, k' * g',
        ⟨mul_mem c'.1 c.1, (coordinate_cell c'.2 _).trans c.2⟩, by rw [mul_assoc, ← mul_assoc k, d', one_mul, d]⟩ }
  have extract_witness_from_existential_bounded_field_degree_framework : shift_le_out G := fun g ⟨a, b, g', c, d⟩ => ⟨b.2, g', ⟨a.action_preserves_membership d, c, g, b, mul_eq_one_comm.1 d⟩, d, mul_eq_one_comm.1 d⟩
  have al := combined_gauge_map ((p_adic_complete_regular.tangent_space_def r G).comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[r])) (fun x a y b => show topologically_nilpotent_approx r G (ad D.L _ (ad D.L _ x *ᵥ y)) from
    ad_antisymmetry_lie_algebra_adjoint_properties x y ▸ commutator_in_submonoid extract_witness_from_existential_bounded_field_degree_framework a b) fun Z m ε e => by
      obtain ⟨n, s⟩ := hN Z m
      obtain ⟨a, c, a0, idempotent_commutes_with_a⟩ := exp_continuous_path n
      have k : ∀ᶠ t : ℚ_[r] in 𝓝 0, root_group_element D (t • Z) ∈ S ∧ ‖root_group_element D (t • Z)‖ ≤ 1 := by
        filter_upwards [((continuous_id.smul c).norm.tendsto 0).eventually_lt_const (u := 1) (by simp)] with t h
        exact ⟨s t, (unit_near_one_has_bounded_inverse (by simpa [idempotent_commutes_with_a] using h)).choose_spec.2.1⟩
      filter_upwards [l_pow_tendsto_zero.eventually k, (neg_zero (G := ℚ_[r]) ▸ l_pow_tendsto_zero.neg).eventually k, reversed_projection (l := r) ‖ad D.L ℚ_[r] Z‖ (pow_pos (height_zero_real (l := r)) 2),
        l_pow_tendsto_zero.eventually (Metric.tendsto_nhds.1 (c.tendsto 0) ε e)] with j matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2
      have hm := exp_ad_mem_set (L := D.L) (y := (r : ℚ_[r]) ^ j • Z) (by rw [ad_smul_linear_bilinear_symplectic_bounds, norm_smul, norm_pow]; exact unit_shift_lemma.le)
      have := exp_conjugation_nilpotent (scalar_nilpotent_ad n (r ^ j)) (mul_one 1)
      rw [one_mul, mul_one, one_mul, mul_one] at this
      rw [this] at hm
      rw [neg_smul] at matrix_left_inverse
      exact ⟨_, idempotent_commutes_with_a _ ▸ show root_group_element D _ ∈ G from ⟨hm, matrix_right_inverse, _, matrix_left_inverse, exp_inverse_product (scalar_nilpotent_ad n _)⟩, by rwa [a0, dist_eq_norm] at pair_four_eq_neg_2⟩
  obtain ⟨ε, e0, h⟩ := p_adic_complete_regular.cocycle_ray_open (l := r) extract_witness_from_existential_bounded_field_degree_framework {g | parabolic_automorphism_structure D.L g} (fun g m x max_bound_bounded_arithmetic_instances_3_2 => m.1.mul max_bound_bounded_arithmetic_instances_3_2) fun X t a h1 h2 h3 => by
    obtain ⟨y, rfl⟩ := mod_three_cancellation_stabilizer.shift_deriv D.mem X t a h1 h2 h3
    exact al.ge (x := y) trivial
  refine ⟨ε, e0, fun g component_x d => Metric.mem_closure_iff.2 fun ε' e' => ?_⟩
  obtain ⟨k, m, d'⟩ := h g component_x.2 ((matrix_norm_lt_iff_entries_lt e0).2 d).le ε' e'
  exact ⟨k, m.2.1.1, by rwa [dist_comm, dist_eq_norm]⟩

theorem eigenvector_implies_nilpotent_ad {K : Type} [Field K] [CharZero K] {h Z : vec_2 D.n K} {m : ℤ} (m0 : m ≠ 0) (w : Z ∈ p_adic_condition (ad D.L _ h) m) :
    IsNilpotent (ad D.L K Z) := by
  have e := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) h Z
  rw [mem_wt_iff_eigenvalue.1 w, ad_smul_linear_bilinear_symplectic_bounds] at e
  generalize ad D.L _ h = H, ad D.L _ Z = B at e
  by_contra n
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => (j * m : K)) (fun i j e =>
    Nat.cast_injective (mul_right_cancel₀ (Int.cast_ne_zero.2 m0) e)) (fun j => Module.End.hasEigenvalue_of_hasEigenvector
      (x := B ^ j) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun z => n ⟨j, z⟩⟩)
    (Module.End.finite_hasEigenvalue (LinearMap.mulLeft K H - LinearMap.mulRight K H))
  change H * B ^ j - B ^ j * H = _
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show H * B ^ (j + 1) - B ^ (j + 1) * H = (H * B ^ j - B ^ j * H) * B + B ^ j * (H * B - B * H) by rw [pow_succ]; noncomm_ring,
      ih, ← e, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul, Nat.cast_succ, add_one_mul]
theorem irreducible_submodule_trivial {h : vec_2 D.n ℚ_[r]} (t : ⨆ k, p_adic_condition (ad D.L _ h) k = ⊤) (w : Z ∈ p_adic_condition (ad D.L _ h) 2)
    (al : ∀ W : Submodule ℚ_[r] (vec_2 D.n ℚ_[r]), Z ∈ W → (∀ b, ∀ w ∈ W, ad D.L _ b *ᵥ w ∈ W) → W = ⊤) (W) (s : Lie.Sub D.L W)
    (n : ∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ p_adic_condition (ad D.L _ h) m}, Y ∈ W) : W = ⊤ := by
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ_[r] (vec_2 D.n ℚ_[r]), ∀ x, x ∈ U ↔ ∀ W, Lie.Sub D.L W ∧
    (∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ p_adic_condition (ad D.L _ h) m}, Y ∈ W) → x ∈ W := ⟨sInf _, fun _ => Submodule.mem_sInf⟩
  have u1 : Lie.Sub D.L U := fun x a y b => (hU _).2 fun W c => c.1 x ((hU x).1 a W c) y ((hU y).1 b W c)
  have double_submodule_via_product : ∀ Y m, m ≠ 0 → Y ∈ p_adic_condition (ad D.L _ h) m → Y ∈ U := fun Y m a b => (hU Y).2 fun W c => c.2 Y ⟨m, a, b⟩
  suffices H : ⊤ ≤ (mod_three_cancellation_stabilizer.compatible_embedding_structure (U : Set _) U).comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[r]) from
    eq_top_iff.2 fun x _ => (hU x).1 ((al U (double_submodule_via_product Z 2 two_ne_zero w) fun b => H (x := b) trivial).ge trivial) W ⟨s, n⟩
  refine t.ge.trans (iSup_le fun m b graded_alg_hom_iterated y my => show ad D.L _ b *ᵥ y ∈ U from ?_)
  obtain rfl | m0 := eq_or_ne m 0
  · refine ((hU y).1 my (U ⊓ U.comap (ad D.L _ b).mulVecLin) ⟨fun x a y c => ⟨u1 x a.1 y c.1, ?_⟩, fun Y ⟨m, a, c⟩ =>
      ⟨double_submodule_via_product Y m a c, double_submodule_via_product _ m a (mem_wt_iff_eigenvalue.2 ?_)⟩⟩).2
    · show ad D.L _ b *ᵥ ad D.L _ x *ᵥ y ∈ U
      rw [twisted_discriminant]
      exact U.add_mem (u1 _ a.2 y c.1) (u1 x a.1 _ c.2)
    · rw [mulVecLin_apply, twisted_discriminant, mem_wt_iff_eigenvalue.1 graded_alg_hom_iterated, mem_wt_iff_eigenvalue.1 c]; simp [ad_zero_simultaneous_diagonalization_lie, mulVec_smul]
  · exact u1 b (double_submodule_via_product b m m0 graded_alg_hom_iterated) y my

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
