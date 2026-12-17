import Proofs.power_bound_divisibility

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.p_adic_norm_denominator_and_twist_reduction
open Matrix NumberField Finset galois_valuation_matrix_polynomial
open frobenius_lift_framework (is_clearable_by_scaling)
open E (vector_field_and_frame_conditions)

theorem p_adic_norm_formula (l : e7_structure) {N : ℕ} (h : 0 < N) : ‖(N : ℚ_[l])‖ = ((l.1 : ℝ) ^ N.factorization l)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ l.2,
    _root_.zpow_neg, zpow_natCast]
theorem height_one_inv_le_two (l : e7_structure) : (1 : ℝ) < l.1 := Nat.one_lt_cast.2 l.2.one_lt
theorem bound_mono_real {n : ℕ} {K : Type} [Field K] {v : Val K} {r s : ℝ} {g : GL (Fin n) K} (h : shift_le_out v r g) (l : r ≤ s) : shift_le_out v s g :=
  ⟨fun i j => (h.1 i j).trans l, fun i j => (h.2 i j).trans l⟩
theorem bottom_iff_le_closure {n : ℕ} {K : Type} [Field K] {S : Set (sq_matrix n K)} {g : GL (Fin n) K} : g ∈ monotone_sub S ↔ ∀ a ∈ S, a * g.1 = g.1 * a :=
  ⟨fun h => h.1, fun h => ⟨h, fun a m => (Commute.units_inv_right (h a m)).eq⟩⟩
theorem denominator_divisibility_upward {n N N' : ℕ} {α : sq_matrix n ℚ} (h : is_clearable_by_scaling N α) (d : N ∣ N') (p : 0 < N') : is_clearable_by_scaling N' α := by
  obtain ⟨k, rfl⟩ := d
  obtain ⟨-, a, A, B, hA, hB⟩ := h
  have : ∀ (A : sq_matrix n ℤ) (β : sq_matrix n ℚ), frobenius_lift_framework.map_int_to_rat A = (N : ℚ) • β → frobenius_lift_framework.map_int_to_rat (k • A) = ((N * k : ℕ) : ℚ) • β := fun A β e => by
    rw [Nat.cast_mul, mul_comm, mul_smul, ← e]; ext; simp only [frobenius_lift_framework.map_int_to_rat, map_apply, Matrix.smul_apply]; simp
  exact ⟨p, a, _, _, this A _ hA, this B _ hB⟩
theorem zmultiples_of_dvd {a b : Type} {q q' : ℕ} {A : Matrix a b ℂ} (h : is_integer_matrix_shimura_heights_and_zariski_topology q A) (d : q ∣ q') : is_integer_matrix_shimura_heights_and_zariski_topology q' A := by
  obtain ⟨k, rfl⟩ := d
  intro i j
  have := (h i j).nsmul k
  simpa [mul_comm, mul_left_comm, mul_assoc] using this
theorem factorization_divisor_existence (m : e7_structure → ℕ) {N : ℕ} (p : 0 < N) (h : ∀ l, l.1 ^ m l ∣ N) : ∃ M, M ∣ N ∧ ∀ l : e7_structure, M.factorization l = m l := by
  have k : ∀ a, (if h : a.Prime then m ⟨a, h⟩ else 0) ≤ N.factorization a := fun a => by
    split_ifs with e
    exacts [(e.pow_dvd_iff_le_factorization p.ne').1 (h ⟨a, e⟩), zero_le]
  let f : ℕ →₀ ℕ := Finsupp.onFinset N.factorization.support _ fun a e =>
    Finsupp.mem_support_iff.2 fun z => e (Nat.le_zero.1 (z ▸ k a))
  exact ⟨_, Nat.prod_pow_dvd_of_le_factorization (f := f) k, fun l => by
    rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (f := f) k]; exact dif_pos l.2⟩
def mono {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q q' : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q) (d : q ∣ q') (p : 0 < q') : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q' :=
  { b with
    quarter_min := let ⟨a, _, ⟨c₁, c₂, c₃, c₄, h_witness_32, c₆⟩, e, f⟩ := b.quarter_min
      ⟨a, p, ⟨c₁, c₂, c₃, c₄, h_witness_32.trans (Nat.cast_le.2 (Nat.le_of_dvd p d)), c₆⟩, e.trans (Int.natCast_dvd_natCast.2 d), f⟩
    rat := ⟨b.rat.1, b.rat.2.1, zmultiples_of_dvd b.rat.2.2.1 d, zmultiples_of_dvd b.rat.2.2.2.1 d, b.rat.2.2.2.2⟩ }
theorem map_le_map_mulVecLin {n : ℕ} {U : nat_le_mul_class n} (σ : ℂ ≃+* ℂ) {a : vec_2 n ℂ} (h : a ∈ cons_bit U) : σ ∘ a ∈ cons_bit U :=
  L.lie_algebra_galois_descent.2 fun φ => L.lie_algebra_galois_descent.1 h (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q : ℕ} {s : braid_structure i c q}
theorem bounded_search_existence (τ : auxiliary_data_weight_decomposition_proximity s) : ∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).direct_sum_decomposition ρ → is_vanishing_on_set i.F ρ (.refl ℂ) → is_vanishing_on_set s.L ρ (.refl ℂ) := by
  intro l m ρ col_dot_symm component_x z hz
  obtain ⟨a, a1, a0, -, a2, a3⟩ := (τ.pl l m).2.2.2.2.2.2.2.1
  have k := a3 ρ ((τ.v l).iso ρ col_dot_symm) (ext fun x y => component_x _ (s.fl.2.2.1 x y).2) (ext fun x y => component_x _ (s.fl.2.2.2.2.1 x y).2)
    fun x => ⟨fun h => by simpa [Function.comp_def] using map_le_map_mulVecLin ρ.symm h, map_le_map_mulVecLin ρ⟩
  obtain ⟨j, theta_nonvanishing_teichmuller_lift_congruence⟩ := Function.ne_iff.1 a0
  obtain ⟨st, mem⟩ := s.scaling_factor_existence.1.to_onnf_abbrev c a a1 a2
  replace st : star (a j) = -a j := congrFun st j
  replace k : ρ (a j) = a j := congrFun k j
  have map_to_V : star z ∈ s.L := (s.scaling_factor_existence.1.pt.2.2.2.2 starRingAut z hz).1
  have h1 : ρ (z + star z) = z + star z := component_x _ (s.fl.2.1 _ (add_mem hz map_to_V) (by rw [star_add, star_star, add_comm]))
  have h2 : ρ ((z - star z) * a j) = (z - star z) * a j := component_x _ (s.fl.2.1 _ (mul_mem (sub_mem hz map_to_V) (mem j)) (by
    rw [star_mul', st, star_sub, star_star]; ring))
  rw [map_mul, k, mul_left_inj' theta_nonvanishing_teichmuller_lift_congruence, map_sub] at h2
  rw [map_add] at h1
  show ρ z = z
  linear_combination (h1 + h2) / 2

set_option maxHeartbeats 800000 in
theorem idempotent_extension_to_smaller_motive_main (idempotent_extension_conditional : transfer_existence_weight_decomposition_proximity) (dim_implies_structural_property : transfer_bounded_covering) (diagonal_torus_element_root_group_frobenius : global_element_property) (la : separation_bound) (lb : existence_of_ideals_IJ) (p_adic_prime_nonzero : base_case_congruence_lift) (ultrafilter_limit : inversion_conjugacy) (norm_bound_via_real_span : heat_kernel_expansion) (q_properties_instance : q_properties) : approximation_existence_weight_decomposition_proximity := by
  intro D D' c f
  by_cases h_remaining_16 : W.irreducibility_and_nonzero D
  swap
  · exact ⟨0, 0, fun _ _ => ⟨0, fun _ _ s => (h_remaining_16 s.hy.1).elim⟩⟩
  obtain ⟨tuple_x, idempotent_extension_conditional⟩ := idempotent_extension_conditional D h_remaining_16 f
  obtain ⟨c₁, hc⟩ : ∃ x, x = tuple_x + c + f + 2 := ⟨_, rfl⟩
  obtain ⟨kernel_zero_submodule, dim_implies_structural_property⟩ := dim_implies_structural_property c₁
  obtain ⟨Cb, diagonal_torus_element_root_group_frobenius⟩ := diagonal_torus_element_root_group_frobenius c₁
  obtain ⟨a₁, la⟩ := la c₁
  obtain ⟨a₂, lb⟩ := lb c₁
  obtain ⟨a₃, ultrafilter_limit⟩ := ultrafilter_limit c₁
  refine ⟨c₁, a₁ + a₂ + a₃, fun C hC => ?_⟩
  obtain ⟨x₁, la⟩ := la C (by omega)
  obtain ⟨x₂, lb⟩ := lb C (by omega)
  obtain ⟨x₃, ultrafilter_limit⟩ := ultrafilter_limit C (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (2 * c₁).factorial + tuple_x := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ x, x = x₁ + x₂ + 4 * C + 1 + (e₁ + (e₁ + 1 + 1) * Cb) * (kernel_zero_submodule + Cb + 1) := ⟨_, rfl⟩
  refine ⟨C', fun i q s τ hf => ?_⟩
  obtain ⟨h_finite_place_log, _, vec_val_fin_to_nat_valued⟩ := s.fl.2.2.2.2.2.2
  obtain ⟨D₁, countable_alg_closed, n1, hqb, ⟨b₀⟩⟩ := idempotent_extension_conditional i.F s.ε s.fl.1 hf (fun x y => (s.fl.2.2.2.1 x y).2) s.determinant_nat_abs.1.fa.1 (fun z =>
    s.determinant_nat_abs.1.mu.2.2.2.1 (by rw [← s.determinant_nat_abs.1.fa.2.1, z, zero_mul, zero_mulVec])) s.determinant_nat_abs.1.fa.2.2.1 s.determinant_nat_abs.1.fa.2.2.2
  obtain ⟨q₀, hq₀⟩ : ∃ x, x = q * (2 * c₁).factorial * countable_alg_closed := ⟨_, rfl⟩
  have q0 : 0 < q₀ := hq₀ ▸ mul_pos (mul_pos s.scaling_factor_existence.1.pt.2.1 (Nat.factorial_pos _)) b₀.quarter_min.2.1
  have qq : q ∣ q₀ := hq₀ ▸ (dvd_mul_right _ _).mul_right _
  have b := mono b₀ (hq₀ ▸ dvd_mul_left _ _) q0
  obtain ⟨δ, w, t, δ₀, m, intermediate_field_witness, adjusted_weight, h_triangular, co, m0, hm, downward_map, scaled_x_squared, tb⟩ := diagonal_torus_element_root_group_frobenius D D' D₁ i c q q₀ s τ b qq (by omega) (by omega) (bounded_search_existence τ)
  replace dim_implies_structural_property := dim_implies_structural_property D D' D₁ i c q q₀ s τ b δ w δ₀ (hq₀ ▸ mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.2 b₀.quarter_min.2.2.2.1)) (by omega)
    adjusted_weight h_triangular co
  obtain ⟨q₁, hq₁⟩ : ∃ x, x = (q₀ * m) ^ (kernel_zero_submodule + Cb + 1) := ⟨_, rfl⟩
  have q_bracket_bound : 0 < q₁ := by rw [hq₁]; positivity
  have dq : ∀ k, k ≤ kernel_zero_submodule + Cb + 1 → q₀ ^ k ∣ q₁ := fun k h =>
    hq₁ ▸ (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _).trans (pow_dvd_pow _ h)
  have d1 : q₀ ∣ q₁ := pow_one q₀ ▸ dq 1 (by omega)
  have nb : ∀ l : e7_structure, ‖((q₀ * m : ℕ) : ℚ_[l]) ^ Cb‖⁻¹ ≤ (l.1 : ℝ) ^ q₁.factorization l := fun l => by
    rw [← Nat.cast_pow, p_adic_norm_formula l (by positivity), inv_inv]
    exact pow_le_pow_right₀ (height_one_inv_le_two l).le ((Nat.factorization_le_iff_dvd (by positivity) q_bracket_bound.ne').2
      (hq₁ ▸ pow_dvd_pow _ (by omega)) l)
  have pd : ∀ (l : e7_structure) x k, x ≤ k * q₁.factorization l → l.1 ^ x ∣ q₁ ^ k := fun l x k h => (pow_dvd_pow _ h).trans (by
    rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)
  have om : ∀ l ∈ τ.𝓛, ¬ τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1 → τ.a l ≤ 2 * C * q₁.factorization l :=
    fun l m h => by_contra fun k => h (by
      obtain ⟨-, -, -, height_zero_real, r1, -⟩ := τ.pl l m
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (height_one_inv_le_two l).le (by omega : _ ≤ 2 * τ.a l - 2 + 1)) height_zero_real.le).trans_lt ?_
      rw [pow_succ, ← mul_assoc]
      exact mul_lt_of_lt_one_left (one_pos.trans (height_one_inv_le_two l)) r1)
  classical
  let τ' : auxiliary_data_weight_decomposition_proximity s := { τ with
    𝓛 := τ.𝓛.filter fun l => τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1
    pl := fun l m => τ.pl l (mem_filter.1 m).1 }
  have join_span_pair_torus_invariant : ∀ l : e7_structure, shifted_finsupp_construction l t ∈ G D₁.L ℚ_[l] ⊓ monotone_sub {(shifted_finsupp_construction l δ).1, (shifted_finsupp_construction l w).1} := fun l => ⟨((q_properties_instance D₁).1 t scaled_x_squared.1.1).1 l, bottom_iff_le_closure.2 (by
    have k : ∀ a : algebraic_group_decomposition D₁.n, a.1 ∈ ({δ.1, w.1} : Set _) → (shifted_finsupp_construction l a).1 * (shifted_finsupp_construction l t).1 = (shifted_finsupp_construction l t).1 * (shifted_finsupp_construction l a).1 := fun a h => by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, show a * t = t * a from Units.ext (bottom_iff_le_closure.1 scaled_x_squared.2 _ h)]
    rintro _ (rfl | rfl)
    exacts [k δ (Or.inl rfl), k w (Or.inr rfl)])⟩
  have key : ∀ l : e7_structure, ∃ (drop_prefix_x : degree_bound_transfer D₁.n l) (K' P : _) (e : _) (x I J : ℕ), covering_condition_weight_decomposition_proximity D₁.L K' P (shifted_finsupp_construction l δ) (shifted_finsupp_construction l w) drop_prefix_x e x I J ∧
      l.1 ^ x ∣ q₁ ^ C' * τ'.N ^ 2 ∧ (l.1 ∣ i.p * i.p' → x = 0) ∧ (l.1 = 3 → 0 < x) ∧ (¬ τ.B → drop_prefix_x = shifted_finsupp_construction l t) ∧
      (l ∈ τ'.𝓛 → ∃ d : bounded_valuation_data D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (shifted_finsupp_construction l δ) (shifted_finsupp_construction l w) drop_prefix_x, 0 < x ∧ K' = d.K' ∧ P = d.P C ∧
        e = d.e ∧ I * l.1 ^ τ.a l ≤ l.1 ^ (C' * q₁.factorization l) * J ∧
        b.germ_data_structure (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x) ∧ (l ∉ τ'.𝓛 → (τ.B → drop_prefix_x = 1) ∧ K' = base_case_prop D₁.L l ∧
        P = bounded_kernel_set D₁.L (p_adic_val l) (l.1 ^ (3 * x))⁻¹ ∧ e = 0 ∧ I = 1 ∧ J = 1) := fun l => by
    by_cases weight_div_mul_left : l ∈ τ'.𝓛
    · have m' := (mem_filter.1 weight_div_mul_left).1
      have a0 := (τ.pl l m').2.1
      obtain ⟨-, t₀, d, -, span_of_algebra_map_image⟩ := dim_implies_structural_property l m' (q₁.factorization l) (by
        simpa using (Nat.factorization_le_iff_dvd (by positivity) q_bracket_bound.ne').2 (dq kernel_zero_submodule (by omega)) l)
      have dvd_map : ∀ x, x ≤ C' → l.1 ^ (2 * τ.a l + x * q₁.factorization l) ∣ q₁ ^ C' * τ'.N ^ 2 := fun x h => by
        rw [add_comm, pow_add, pow_mul' _ 2]
        exact mul_dvd_mul (pd l _ _ (Nat.mul_le_mul_right _ h)) (pow_dvd_pow_of_dvd (dvd_prod_of_mem _ weight_div_mul_left) 2)
      have up : ∀ x J, x ≤ C' → l.1 ^ (x * q₁.factorization l) * J ≤ l.1 ^ (C' * q₁.factorization l) * J := fun x J h =>
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right l.2.pos (Nat.mul_le_mul_right _ h))
      by_cases hB : τ.B
      · obtain ⟨I, J, lo, matrix_entry_bound_conjTranspose⟩ := lb _ _ _ _ _ _ _ _ _ d hB
        exact ⟨_, _, _, _, _, I, J, lo, dvd_map _ (by omega), fun h => ((τ.pl l m').1 h).elim, fun _ => by omega, fun h => (h hB).elim,
          fun _ => ⟨d, by omega, rfl, rfl, rfl, matrix_entry_bound_conjTranspose.trans (up _ _ (by omega)), span_of_algebra_map_image⟩, fun h => (h weight_div_mul_left).elim⟩
      · let d' : bounded_valuation_data D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (shifted_finsupp_construction l δ) (shifted_finsupp_construction l w) (shifted_finsupp_construction l t) := { d with
          extract_witness_from_existential_bounded_field_degree_framework := ⟨d.extract_witness_from_existential_bounded_field_degree_framework.1, d.extract_witness_from_existential_bounded_field_degree_framework.2.1, d.extract_witness_from_existential_bounded_field_degree_framework.2.2.1, bound_mono_real (((tb l).2.2 m').2 _ _ d span_of_algebra_map_image) (nb l)⟩
          tt := ⟨join_span_pair_torus_invariant l, fun h => (hB h).elim, d.tt.2.2⟩ }
        obtain ⟨J, lo, matrix_entry_bound_conjTranspose⟩ := la _ _ _ _ _ _ _ _ _ d' hB
        exact ⟨_, _, _, _, _, 1, J, lo, dvd_map _ (by omega), fun h => ((τ.pl l m').1 h).elim, fun _ => by omega, fun _ => rfl,
          fun _ => ⟨d', by omega, rfl, rfl, rfl, (one_mul _).trans_le (matrix_entry_bound_conjTranspose.trans (up _ _ (by omega))), span_of_algebra_map_image⟩, fun h => (h weight_div_mul_left).elim⟩
    obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩ : ∃ x, x ≤ C' * q₁.factorization l ∧ (l.1 ∣ i.p * i.p' → x = 0) ∧ (l.1 = 3 → 0 < x) ∧
        shift_le_out (p_adic_val l) (l.1 ^ x) (shifted_finsupp_construction l t) := by
      by_cases pp : l.1 ∣ i.p * i.p'
      · exact ⟨0, zero_le, fun _ => rfl, fun h => absurd (Nat.eq_one_of_dvd_coprimes s.hy.2.2.2.2.2.1 pp h.dvd) l.2.ne_one,
          (pow_zero (l.1 : ℝ)).symm ▸ (tb l).1 pp⟩
      refine ⟨_, le_rfl, fun h => (pp h).elim, fun h => mul_pos (by omega) (l.2.factorization_pos_of_dvd q_bracket_bound.ne' (Dvd.dvd.trans (by
        rw [h, hq₀]; exact ((Nat.dvd_factorial three_pos (by omega)).mul_left _).mul_right _) d1)), ?_⟩
      have := Nat.mul_le_mul_right (q₁.factorization l) (by omega : 4 * C + 1 ≤ C')
      by_cases m' : l ∈ τ.𝓛
      · have := om l m' fun h => weight_div_mul_left (mem_filter.2 ⟨m', h⟩)
        refine bound_mono_real ((tb l).2.2 m').1 ((mul_le_mul_of_nonneg_right (nb l) (by positivity)).trans ?_)
        rw [← pow_add]
        exact pow_le_pow_right₀ (height_one_inv_le_two l).le (by linarith)
      · exact bound_mono_real ((tb l).2.1 m') ((nb l).trans (pow_le_pow_right₀ (height_one_inv_le_two l).le (Nat.le_mul_of_pos_left _ (by omega))))
    by_cases hB : τ.B
    · exact ⟨1, _, _, 0, x, 1, 1, p_adic_prime_nonzero _ _ _ _ _ _ _ _ (one_mem _) (bound_mono_real ⟨identity_matrix_degree_zero, identity_matrix_degree_zero⟩ (one_le_pow₀ (height_one_inv_le_two l).le)) n0_times_c0_cubed_bound,
        (pd l _ _ x1).mul_right _, c0_prime_bound, n0_times_c0_cubed_bound, fun h => (h hB).elim, fun h => (weight_div_mul_left h).elim, fun _ => ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, _, 0, x, 1, 1, p_adic_prime_nonzero _ _ _ _ _ _ _ _ (join_span_pair_torus_invariant l) delta_le_v0_times_two_pow_T n0_times_c0_cubed_bound, (pd l _ _ x1).mul_right _, c0_prime_bound, n0_times_c0_cubed_bound, fun _ => rfl,
        fun h => (weight_div_mul_left h).elim, fun _ => ⟨fun h => (hB h).elim, rfl, rfl, rfl, rfl, rfl⟩⟩
  choose drop_prefix_x K' P e x I J matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2 K_difference_in_span bounded_isotropic_set_cardinality ackermann_7_realization using key
  choose d bounded_isotropic_set_cardinality using bounded_isotropic_set_cardinality
  have triangular_action_conditions : 0 < q₁ ^ C' * τ'.N ^ 2 := mul_pos (pow_pos q_bracket_bound _) (pow_pos (prod_pos fun l _ => pow_pos l.2.pos _) _)
  obtain ⟨M, good_point_struct, M2⟩ := factorization_divisor_existence x triangular_action_conditions matrix_left_inverse
  have M0 := Nat.pos_of_dvd_of_pos good_point_struct triangular_action_conditions
  have main_structure_graded_algebra_evaluation_complex : ∀ l : e7_structure, l.1 ∣ M ↔ 0 < x l := fun l => by rw [l.2.dvd_iff_one_le_factorization M0.ne', M2]; rfl
  have rational_cast_linear_maps : ∀ l : e7_structure, l ∈ M.primeFactors.subtype Nat.Prime ↔ l.1 ∣ M := fun l =>
    mem_subtype.trans ((Nat.mem_primeFactors_of_ne_zero M0.ne').trans (and_iff_right l.2))
  refine ⟨τ', q₁, ?_, ?_, ⟨⟨D₁, mono b d1 q_bracket_bound, M, δ, w, ⟨K', P, drop_prefix_x, e, I, J, _, ⟨b.quarter_min.1, M0, (main_structure_graded_algebra_evaluation_complex ⟨3, Nat.prime_three⟩).2 (pair_four_eq_neg_2 _ rfl), rational_cast_linear_maps⟩,
    fun l => (M2 l).symm ▸ matrix_right_inverse l, ?_⟩, d, ⟨qq.trans d1, by omega, by omega, Nat.coprime_of_dvd fun k conditional_select a b =>
      ((main_structure_graded_algebra_evaluation_complex ⟨k, conditional_select⟩).1 a).ne' (unit_shift_lemma _ b), good_point_struct⟩, ⟨intermediate_field_witness, adjusted_weight, fun a h => ⟨(downward_map a h).1, denominator_divisibility_upward (downward_map a h).2.1 (dq _ (by omega)) q_bracket_bound, (downward_map a h).2.2⟩⟩,
    fun l m => let ⟨a, b, c, d, e, f⟩ := bounded_isotropic_set_cardinality l m; ⟨(rational_cast_linear_maps l).2 ((main_structure_graded_algebra_evaluation_complex l).2 a), b, c, d, e, (mem_filter.1 m).2, f.on, f.off⟩,
    fun l m => (M2 l).symm ▸ (ackermann_7_realization l m).2⟩⟩⟩
  · have matrix_determinant_diophantine_approximation : 2 ≤ q + 2 := by omega
    have h0 : q₀ ≤ (q + 2) ^ e₁     := by
      rw [hq₀, h₁, pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by rw [pow_one]; omega) (le_A_V_K matrix_determinant_diophantine_approximation _)) (hqb.trans (Nat.pow_le_pow_left (by omega) _))
    refine hq₁ ▸ (two_pow_q_leq_C (a :=     e₁ + (e₁ + 1 + 1) * Cb) ?_ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    rw [pow_add]
    exact Nat.mul_le_mul h0 (hm.trans (two_pow_q_leq_C (sum_bounded_by_pow matrix_determinant_diophantine_approximation h0 (matrix_determinant_diophantine_approximation.trans_eq (pow_one _).symm)) _))
  · rw [auxiliary_data_weight_decomposition_proximity.N, ← prod_filter_not_mul_prod_filter τ.𝓛 fun l => τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (pow_pos q_bracket_bound _) (finset_prod_dvd_of_each_dvd _ _ fun l m => pd l _ _
      ((om l (mem_filter.1 m).1 (mem_filter.1 m).2).trans (Nat.mul_le_mul_right _ (by omega)))))
  · by_cases hB : τ.B
    · obtain ⟨a, a1, a2⟩ := norm_bound_via_real_span D₁ b.quarter_min.1 τ'.𝓛 drop_prefix_x M M0 (fun l m => (ultrafilter_limit _ _ _ _ _ _ _ _ _ (d l m) hB).1) fun l m => (ackermann_7_realization l m).1 hB
      exact ⟨a, a1, fun l => (matrix_right_inverse l).tag_of.2.2.1 (by rw [← M2, ← p_adic_norm_formula l M0]; exact a2 l)⟩
    · exact ⟨t, scaled_x_squared.1, fun l => by rw [K_difference_in_span l hB, inv_mul_cancel]; exact one_mem _⟩

end almost_complex_lattice_automorphic.weight_decomposition_proximity.p_adic_norm_denominator_and_twist_reduction
