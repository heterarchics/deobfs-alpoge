import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.integral_lattice_valuation
import Proofs.theta_function_quartic_identity
import Proofs.theta_lattice_equivalence

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K

variable {n : Type} [Fintype n] [DecidableEq n] {g r p q : ℕ} [Fact p.Prime] {L : field_structure_def}
  {ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ θ' : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic} {Φ Φ' : group_action_on_matroid L n} {τ : stabilizer_of_intermediate_field L}

theorem torsion_element_decomposition {m : ℕ} (z : r ≠ 0) (d : m ∣ r) {a : pair_of_rational_vectors n} (h : m • a ∈ growth_condition_transcendence_degree_bounds_6 n) :
    ∃ (b : extended_index_type_sieve_bilinear_intersection_axioms n r) (s : ℚ), ∀ {k : Type} [Field k] {E : ℚ → k} {θ : pair_of_rational_vectors n → k}, quadratic_fourier_condition E θ →
      θ a = E s * θ (project_to_tail b) := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨w, e⟩ := antisymmetric_bilinear_lattice.membership_via_pair_embedding.1 (show (m * c) • a ∈ growth_condition_transcendence_degree_bounds_6 n by rw [mul_comm, mul_smul]; exact nsmul_mem h c)
  obtain ⟨b, l, -⟩ := antisymmetric_bilinear_lattice.exists_b_mod_submodule z e
  exact ⟨b, _, fun k => (congrArg _ (add_sub_cancel _ _).symm).trans (k.left_mult_conjugation.affine_transform (project_to_tail b) _ l)⟩

theorem galois_action_preserves_lattice {a a' : pair_of_rational_vectors n} {N : ℕ} (e : Φ τ a = a') (h : N • a ∈ growth_condition_transcendence_degree_bounds_6 n) : N • a' ∈ growth_condition_transcendence_degree_bounds_6 n := by
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at h ⊢
  rw [← e, ← map_nsmul, h, map_zero]

theorem epsilon_rational_value_norm_one (h : quadratic_fourier_condition E θ) (s : ℚ) : ‖ε (E s)‖ = 1 := by
  have k : ∀ N : ℕ, E s ^ N = E (N * s) := fun N => by
    induction N with
    | zero => simp [antisymmetric_bilinear_lattice.e_zero_eq_one_antisymmetric_bilinear_lattice h.left_mult_conjugation]
    | succ N ih => rw [pow_succ, ih, ← h.left_mult_conjugation.add]; congr 1; push_cast; ring
  have := k (2 * s.den)
  rw [show ((2 * s.den : ℕ) : ℚ) * s = 2 * s.num by push_cast; rw [mul_assoc, Rat.den_mul_eq_num],
    antisymmetric_bilinear_lattice.e_two_mul_eq_one_of_mem h.left_mult_conjugation] at this
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero s.den_nz)).1 ?_
  rw [← norm_pow, ← map_pow, this, map_one, norm_one]

theorem nonvanishing_coefficient_algebraic_lattice_fourier_analysis {k : Type} [Field k] {E : ℚ → k} {θ : pair_of_rational_vectors n → k} (h : quadratic_fourier_condition E θ) (s : multiplicative_submultiplicative θ) {a : pair_of_rational_vectors n}
    (d : dyadic_divisibility a) : ∃ b, theta_term_vanishing_ideal_cone_geometry 4 E θ a b ≠ 0 := by
  obtain ⟨j, d⟩ := d
  obtain ⟨l, l₁, l₂⟩ := s (4 • a) ⟨j, by rw [smul_comm]; exact nsmul_mem d 4⟩
  obtain ⟨w, e⟩ := antisymmetric_bilinear_lattice.membership_via_pair_embedding.1 (show 4 • l ∈ growth_condition_transcendence_degree_bounds_6 n by
    rw [show 4 = 2 * 2 from rfl, mul_smul]; exact nsmul_mem l₁ 2)
  obtain ⟨b, o, -⟩ := antisymmetric_bilinear_lattice.exists_b_mod_submodule four_ne_zero e
  have := h.left_mult_conjugation.affine_transform (4 • a + project_to_tail b) _ o
  rw [add_assoc, add_sub_cancel] at this
  exact ⟨b, mul_ne_zero (antisymmetric_bilinear_lattice.e_ne_zero_x h.left_mult_conjugation _) (right_ne_zero_of_mul (this.symm.trans_ne l₂))⟩

section
variable {R : Subring algebraic_closure_Q_galois_stabilizer_arithmetic} {F : Type} [Field F] [CharP F p] {ρ : R →+* F} (hR : ∀ x, x ∈ R ↔ ‖ε x‖ ≤ 1)
  (hρ : ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) (t : p ≠ 2)
include t

theorem two_ne_zero_in_F_algebraic_lattice_fourier_analysis : (2 : F) ≠ 0 := fun e => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
  ((CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast e)))

include hR hρ

theorem divisibility_implies_lattice_scaling (h : quadratic_fourier_condition E θ) (d : 8 ∣ r) (z : r ≠ 0) {m : algebraic_closure_Q_galois_stabilizer_arithmetic} (m0 : m ≠ 0)
    (b : ∀ b : extended_index_type_sieve_bilinear_intersection_axioms n r, ‖ε (θ (project_to_tail b) / m)‖ ≤ 1) : ∃ ϑ : pair_of_rational_vectors n → R, ∀ a, θ a = m * ϑ a := by
  have two : ‖ε 2‖ = 1 := le_antisymm ((hR 2).1 (ofNat_mem R 2)) (not_lt.1 fun l =>
    two_ne_zero_in_F_algebraic_lattice_fourier_analysis (F := F) t ((map_ofNat ρ 2).symm.trans ((hρ 2).2 l)))
  refine ⟨fun a => ⟨θ a / m, (hR _).2 ?_⟩, fun a => (mul_div_cancel₀ _ m0).symm⟩
  obtain ⟨c, e⟩ := (h.le ((NormedField.toAbsoluteValue _).comp ε.injective) a).2 fun x y => by
    change ‖ε (x + y)‖ ≤ max ‖ε x‖ ‖ε y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  change ‖ε _‖ ≤ ‖ε _‖ at e
  obtain ⟨c', s, k⟩ := torsion_element_decomposition z ((by norm_num : 2 ∣ 8).trans d) (antisymmetric_bilinear_lattice.smul_representative_mem two_ne_zero c)
  rw [k h, map_mul, map_mul, norm_mul, norm_mul, map_pow, norm_pow, two, one_pow, epsilon_rational_value_norm_one h, one_mul,
    one_mul] at e
  refine le_trans ?_ (b c')
  rw [map_div₀, map_div₀, norm_div, norm_div]
  gcongr

omit t in
theorem tau_power_compatibility (f : p_adic_power_condition ε q τ.1) (y : R) : ∃ y' : R, τ.1 y = y' ∧ ρ y' = ρ y ^ q := by
  have l := f y ((hR _).1 y.2)
  have m₁ := (hR _).2 l.le
  obtain ⟨w, e⟩ : ∃ w : R, (w : algebraic_closure_Q_galois_stabilizer_arithmetic) = τ.1 y - y ^ q := ⟨⟨_, m₁⟩, rfl⟩
  rw [← e] at l
  refine ⟨w + y ^ q, ?_, ?_⟩
  · rw [AddMemClass.coe_add, e, SubmonoidClass.coe_pow, sub_add_cancel]
  · rw [map_add, (hρ w).2 l, zero_add, map_pow]

omit t in
theorem rho_power_proportionality {ι : Type} (q₀ : q ≠ 0) (f : p_adic_power_condition ε q τ.1) {x x' : ι → R} {κ : algebraic_closure_Q_galois_stabilizer_arithmetic}
    (h : ∀ b, τ.1 (x b) = κ * x' b) (o : ∃ b, ρ (x b) ≠ 0) (o' : ∃ b, ρ (x' b) ≠ 0) :
    ∃ c, c ≠ 0 ∧ ∀ b, ρ (x b) ^ q = c * ρ (x' b) := by
  have h_kappa_witness : κ ∈ R := by
    obtain ⟨b, o⟩ := o'
    obtain ⟨y, e₁, -⟩ := tau_power_compatibility hR hρ f (x b)
    have := (hR _).1 y.2
    rw [← e₁, h, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 o))).trans this)
  have key : ∀ b, ρ (x b) ^ q = ρ ⟨κ, h_kappa_witness⟩ * ρ (x' b) := fun b => by
    obtain ⟨y, e₁, e₂⟩ := tau_power_compatibility hR hρ f (x b)
    rw [← e₂, ← map_mul]
    exact congrArg ρ (Subtype.ext (e₁.symm.trans (h b)))
  obtain ⟨b, o⟩ := o
  exact ⟨ρ ⟨κ, h_kappa_witness⟩, left_ne_zero_of_mul ((key b).symm.trans_ne (pow_ne_zero q o)), key⟩

omit t in
theorem main_coefficient_power_relation {e : ℚ → R} {ϑ : pair_of_rational_vectors n → R} {m : algebraic_closure_Q_galois_stabilizer_arithmetic} (m0 : m ≠ 0) (he : ∀ s, E s = e s)
    (hθ : ∀ a, θ a = m * ϑ a) (k : quadratic_fourier_condition (fun s => ρ (e s)) fun a => ρ (ϑ a)) (s : multiplicative_submultiplicative fun a => ρ (ϑ a))
    (c : FiniteDimAlgebraicClosure E θ Φ) (q₀ : q ≠ 0) (f : p_adic_power_condition ε q τ.1) {a a' : pair_of_rational_vectors n} (d : dyadic_divisibility a) (u : Φ τ a = a') :
    ∃ c, c ≠ 0 ∧ ∀ b, theta_term_vanishing_ideal_cone_geometry 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a b ^ q =
      c * theta_term_vanishing_ideal_cone_geometry 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a' b := by
  obtain ⟨x, v, v'⟩ : ∃ x : pair_of_rational_vectors n → extended_index_type_sieve_bilinear_intersection_axioms n 4 → R,
      (∀ a b, theta_term_vanishing_ideal_cone_geometry 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧
        ∀ a b, theta_term_vanishing_ideal_cone_geometry 4 E θ a b = m * x a b :=
    ⟨fun a b => e (cross_term_matrix (project_to_tail b) (4 • a)) * ϑ (4 • a + project_to_tail b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [theta_term_vanishing_ideal_cone_geometry, he, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨w, -, hw⟩ := c τ a a' u
  have tm := (_root_.map_ne_zero τ.1).2 m0
  simp only [v]
  refine rho_power_proportionality hR hρ q₀ f (κ := w * m / τ.1 m) (fun b => ?_) (by simpa only [v] using nonvanishing_coefficient_algebraic_lattice_fourier_analysis k s d)
    (by simpa only [v] using nonvanishing_coefficient_algebraic_lattice_fourier_analysis k s (d.imp fun j => galois_action_preserves_lattice u))
  have := congrFun hw b
  rw [Pi.smul_apply, v', v', map_mul, smul_eq_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff tm, mul_comm, this, mul_assoc]

theorem existence_of_lattice_factorization (h : quadratic_fourier_condition E θ) (d : 8 ∣ r) (z : r ≠ 0) (u : full_data_transcendence_bounded_freeness ε fun b : extended_index_type_sieve_bilinear_intersection_axioms n r => θ (project_to_tail b)) :
    ∃ (m : algebraic_closure_Q_galois_stabilizer_arithmetic) (ϑ : pair_of_rational_vectors n → R), m ≠ 0 ∧ (∀ a, θ a = m * ϑ a) ∧ bounded_matrix_structure fun b : extended_index_type_sieve_bilinear_intersection_axioms n r => ρ (ϑ (project_to_tail b)) ≠ 0 := by
  have := NeZero.mk z
  obtain ⟨b₀, -, m0, max_valuation⟩ := u default
  have p0 := norm_pos_iff.2 ((_root_.map_ne_zero ε).2 m0)
  obtain ⟨ϑ, e⟩ := divisibility_implies_lattice_scaling hR hρ t h d z m0 fun b => by
    rw [map_div₀, norm_div, div_le_one p0]
    exact max_valuation b
  refine ⟨_, ϑ, m0, e, fun b => (u b).imp fun b' k => ⟨k.1, mt (hρ _).1 (not_lt.2 ?_)⟩⟩
  have := k.2.2 b₀
  beta_reduce at this
  rwa [e (project_to_tail b'), map_mul, norm_mul, le_mul_iff_one_le_right p0] at this

end

theorem ring_hom_preserves_structure {R : Subring algebraic_closure_Q_galois_stabilizer_arithmetic} {F : Type} [Field F] (ρ : R →+* F) (h : quadratic_fourier_condition E θ) {e : ℚ → R} {ϑ : pair_of_rational_vectors n → R}
    {m : algebraic_closure_Q_galois_stabilizer_arithmetic} (m0 : m ≠ 0) (he : ∀ s, E s = e s) (hθ : ∀ a, θ a = m * ϑ a) :
    quadratic_fourier_condition (fun s => ρ (e s)) fun a => ρ (ϑ a) :=
  quadratic_fourier_condition.map (f := R.subtype) R.subtype_injective ρ m0 (by
    rwa [funext he, funext hθ] at h)

variable (h : quadratic_fourier_condition E θ) (c : FiniteDimAlgebraicClosure E θ Φ) (t : p ≠ 2) (d : 8 ∣ r) (z : r ≠ 0)
  (u : full_data_transcendence_bounded_freeness ε fun b : extended_index_type_sieve_bilinear_intersection_axioms n r => θ (project_to_tail b))
include h c t d z u

theorem phi_fixes_torsion_element (f : p_adic_power_condition ε 1 τ.1) (j : ℕ) (y) (hy : 2 ^ j • y = 0) : Φ τ y = y := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := integral_lattice_valuation.var_selector ε
  obtain ⟨m, ϑ, m0, hθ, conditional_select⟩ := existence_of_lattice_factorization hR hρ t h d z u
  let e (s : ℚ) : R := ⟨E s, (hR _).2 (epsilon_rational_value_norm_one h s).le⟩
  have k := ring_hom_preserves_structure ρ h (e := e) m0 (fun _ => rfl) hθ
  have t' := two_ne_zero_in_F_algebraic_lattice_fourier_analysis (F := F) t
  have s := k.card_product_bound_T t' d z conditional_select
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e'⟩ := QuotientAddGroup.mk_surjective (Φ τ a)
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
  obtain ⟨w, kronecker_delta_index, hw⟩ := main_coefficient_power_relation hR hρ m0 (fun _ => rfl) hθ k s c one_ne_zero f ⟨j, hy⟩ e'.symm
  obtain ⟨A, B, o⟩ := nsmul_kernel_card_eq k k t' s s ⟨1, one_ne_zero, (one_smul _ _).symm⟩ j
  have a₁ := ((o a hy).2 a ⟨j, hy⟩).1 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have a₂ := ((o a hy).2 a' ⟨j, galois_action_preserves_lattice e'.symm hy⟩).1
    ⟨w, kronecker_delta_index, funext fun b => (pow_one _).symm.trans (hw b)⟩
  rw [← e', QuotientAddGroup.eq_iff_sub_mem]
  simpa using sub_mem a₂ a₁

end lattice_reindexing_linear_maps.K

end
