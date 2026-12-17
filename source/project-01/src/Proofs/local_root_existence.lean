import Proofs.covering_structure_spectral
import Proofs.holomorphic_root_differentiability

noncomputable section

open Filter Topology

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem extended_hypotheses_implies_local_root_existence : extended_hypotheses_spectral_sl2_analytic_3 → local_root_existence_and_uniqueness_spectral_sl2_analytic := by
  intro C n a Z
  obtain ⟨d1, -, d3, two_le_W3_two_pow_2, -⟩ := C.D1 n Z
  have g_at_base := (C.germ_at_zero n).1
  have ne : ∀ c : refined_local_solution_data n Z.M, complex_differentiable_chart c → ∀ y ∈ c.target, (to_matrix (toP c y)).det ≠ 0 := fun c h y m z => by
    have := (d3 c (d1 c h).1 y m).2.2
    rw [(g_at_base _ ((d1 c h).2 y m).1).1, z] at this
    simp at this
  have non_degeneracy_transfer_matrix_transcendence : ∀ c c' : refined_local_solution_data n Z.M, complex_differentiable_chart c → complex_differentiable_chart c' → ∀ x ∈ c.source, x ∈ c'.source →
      (to_matrix (toP c (c x))).det = (to_matrix (toP c' (c' x))).det * (to_matrix (sqrt_eight_lambda_eta c c' (c x))).det := fun c c' h h' x m m' => by
    rw [(two_le_W3_two_pow_2 c c' (d1 c h).1 (d1 c' h').1 x ⟨m, m'⟩).2.2.1, (g_at_base _ ((d1 c' h').2 _ (c'.map_source m')).1).2.2.1, Matrix.det_mul]
  have op : ∀ c c' : refined_local_solution_data n Z.M, IsOpen (c.target ∩ c.symm ⁻¹' c'.source) := fun c c' => c.isOpen_inter_preimage_symm c'.open_source
  have nb : ∀ c c' : refined_local_solution_data n Z.M, ∀ x ∈ c.source, x ∈ c'.source → c.target ∩ c.symm ⁻¹' c'.source ∈ 𝓝 (c x) := fun c c' x m m' =>
    (op c c').mem_nhds ⟨c.map_source m, by rw [Set.mem_preimage, c.left_inv m]; exact m'⟩
  have c_prime_is_valid : ∀ c c' : refined_local_solution_data n Z.M, complex_differentiable_chart c → complex_differentiable_chart c' → ∀ y ∈ c.target ∩ c.symm ⁻¹' c'.source, DifferentiableAt ℂ (c' ∘ c.symm) y :=
    fun c c' h h' y m => by
      have := ((two_le_W3_two_pow_2 c c' (d1 c h).1 (d1 c' h').1 (c.symm y) ⟨c.map_target m.1, m.2⟩).2.2.2.2.2 h h').1
      rwa [c.right_inv m.1] at this
  have hd : ∀ c c' : refined_local_solution_data n Z.M, complex_differentiable_chart c → complex_differentiable_chart c' → ∀ y ∈ c.target ∩ c.symm ⁻¹' c'.source,
      DifferentiableAt ℂ (fun y => (to_matrix (sqrt_eight_lambda_eta c c' y)).det) y := fun c c' h h' y m =>
    trivial_type_class.det_bound_divisibility fun i j => differentiableAt_pi.1 (trivial_type_class.fderiv_of_smooth_map_differentiable ((C.e_two_arg_function _ _ _ _ (op c c') fun z q =>
      (c_prime_is_valid c c' h h' z q).differentiableWithinAt).contDiffAt ((op c c').mem_nhds m)) (Pi.single j 1)) i
  have hp : ∀ Γ, nonvanishing_det_condition a Z Γ → ∀ (c : refined_local_solution_data n Z.M) x, complex_differentiable_chart c → x ∈ c.source →
      ∀ᶠ y in 𝓝 (c x), DifferentiableAt ℂ (det_power_times_gamma a Γ c) y := fun Γ p c x h m => by
    obtain ⟨-, c', h', m', q⟩ := p.2 x
    have q' : ∀ᶠ y in 𝓝 (c x), DifferentiableAt ℂ (det_power_times_gamma a Γ c') ((c' ∘ c.symm) y) :=
      (c_prime_is_valid c c' h h' _ (mem_of_mem_nhds (nb c c' x m m'))).continuousAt.eventually (by rw [Function.comp_apply, c.left_inv m]; exact q)
    filter_upwards [nb c c' x m m', q'] with y u v
    refine (((hd c c' h h' y u).pow a).mul (v.comp y (c_prime_is_valid c c' h h' y u))).congr_of_eventuallyEq ?_
    filter_upwards [(op c c').mem_nhds u] with z w
    have := non_degeneracy_transfer_matrix_transcendence c c' h h' _ (c.map_target w.1) w.2
    rw [c.right_inv w.1] at this
    change det_power_times_gamma a Γ c z = (to_matrix (sqrt_eight_lambda_eta c c' z)).det ^ a * det_power_times_gamma a Γ c' (c' (c.symm z))
    simp only [det_power_times_gamma]
    rw [this, c'.left_inv w.2]
    ring
  intro Γ p
  have nz : ∀ c : refined_local_solution_data n Z.M, complex_differentiable_chart c → ∀ y ∈ c.target, det_power_times_gamma a Γ c y ≠ 0 := fun c h y m =>
    mul_ne_zero (pow_ne_zero a (ne c h y m)) (p.2 _).1
  refine ⟨fun c x h m => ⟨hp Γ p c x h m, nz c h _ (c.map_source m), fun c' h' m' => ⟨non_degeneracy_transfer_matrix_transcendence c c' h h' x m m',
    eventually_of_mem (nb c c' x m m') (hd c c' h h')⟩, fun ζ e => trivial_type_class.exists_root_extending_independent_tuple (hp Γ p c x h m) (nz c h _ (c.map_source m)) p.1 e⟩,
    fun Γ' p' => trivial_type_class.holomorphic_on_compact_manifold_is_locally_constant (E := E n) fun x => ?_⟩
  have m := mem_chart_source (E n) x
  have h := Z.c_prime_is_valid x
  generalize chartAt (E n) x = c at m h
  filter_upwards [hp Γ' p' c x h m, hp Γ p c x h m, c.open_target.mem_nhds (c.map_source m)] with y u v w
  refine (u.mul (v.inv (nz c h y w))).congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds w] with z k
  exact (mul_div_mul_left _ _ (pow_ne_zero a (ne c h z k))).symm.trans (div_eq_mul_inv _ _)

end ideal_saturation_main_theorems.spectral_sl2_analytic
