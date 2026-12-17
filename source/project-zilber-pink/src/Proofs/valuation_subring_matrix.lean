import Proofs.dense_predicate_transfer
import Proofs.eigenbasis_weight_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.monic_weighted_homogeneous_structure
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q almost_complex_lattice_automorphic.derivations_valuations_frobenius.fixed_weight_structure
open almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 (mul_integral_extension_automorphism_2 norm_injective)
open almost_complex_lattice_automorphic.transfer_structure_congruence (map_int_to_rat congruent_mod_N_refl relation_M_symmetric relation_M_transitive approx_cong_mul congruent_mod_N_iff_map_zmod approx_sequence)
open almost_complex_lattice_automorphic.matrix_degree_bounded (transcendental_witness multiplier_structure Eqv le_pow_base_bound transpose_2 growth_param_conditions)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d n i : ℕ} {v : transcendental_witness p} {V : ValuationSubring ℂ} {𝔱 : nat_le_mul_class D.n}

theorem cauchy_seq_rat_is_int (hp : p.Prime) (v : transcendental_witness p) {z : ℤ} (k : ℕ) : ∀ x : ℚ, p ^ k * x = z → (x : ℂ) ∈ v.V → ∃ y : ℤ, x = y := by
  induction k with
  | zero => exact fun x h _ => ⟨z, by simpa using h⟩
  | succ k j =>
    intro x h m
    obtain ⟨y, e⟩ := j (p * x) (by rw [← h]; ring) (by push_cast; exact mul_mem (natCast_mem _ p) m)
    by_cases c : (p : ℤ) ∣ y
    · obtain ⟨y, rfl⟩ := c
      exact ⟨y, mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (by exact_mod_cast e)⟩
    have a := valuation_of_prime_coprime (v := v) hp ((Nat.Prime.coprime_iff_not_dvd hp).2 (mt Int.natCast_dvd.2 c)).symm
    have b : (y.natAbs : ℂ) = p * (y.sign * x) := by
      rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, ← Rat.cast_intCast y, ← e]; push_cast; ring
    rw [b, map_mul] at a
    exact (a.not_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 (mul_mem (intCast_mem _ _) m)))).elim
def valuation_subring_matrix (V : ValuationSubring ℂ) (n : ℕ) : Subring (sq_matrix n ℚ) := (evaluation_subspace V n).comap (Rat.castHom ℂ).mapMatrix
theorem smul_zero_is_zero (A : sq_matrix n ℤ) : map_int_to_rat A ∈ valuation_subring_matrix V n := int_matrix_maps_into_valuation_subring A
theorem embed_to_r_vector {c : ℚ} {X : sq_matrix n ℚ} (h : (c : ℂ) ∈ V) (k : X ∈ valuation_subring_matrix V n) : c • X ∈ valuation_subring_matrix V n := matrix_valuation_subring_mem_iff.2 fun a b =>
  (Rat.cast_mul c (X a b)).symm.subst (motive := (· ∈ V)) (mul_mem h (matrix_valuation_subring_mem_iff.1 k a b))
theorem inverse_p_less_than_one (hp : p.Prime) (c : d.Coprime p) (k : ℕ) : ((k / d : ℚ) : ℂ) ∈ v.V := (v.V.valuation_le_one_iff _).1 (by
  push_cast; rw [map_div₀, valuation_of_prime_coprime hp c, div_one]; exact (v.V.valuation_le_one_iff _).2 (natCast_mem _ k))
theorem indicator_nnreal_module_map_teichmuller (hp : p.Prime) (v : transcendental_witness p) (two_pow_le_ack_three : Nat.Coprime 3 p) {u w : ℕ → sq_matrix n ℤ} {α α' θ θ' β : sq_matrix n ℚ} {A₁ A₂ T₁ T₂ B : sq_matrix n ℤ}
    (l : canonical_submodule_pair u w α β) (wronskian_growth_bound : approx_sequence u) (matrix_to_complex : approx_sequence w) (W_cubed_zero : congruent_mod_n 3 (w 3) 1) (u1 : ∀ M : ℕ, M.Coprime p → congruent_mod_n M (u M) 1)
    (inv_apply_2 : ∀ N, 0 < N → ∃ U, congruent_mod_n N (u N * U) 1) (a₁ : map_int_to_rat A₁ = ((p ^ i : ℕ) : ℚ) • α) (a₂ : map_int_to_rat A₂ = ((p ^ i : ℕ) : ℚ) • α') (twisted_section : α * α' = 1)
    (t₁ : map_int_to_rat T₁ = (d : ℚ) • θ) (t₂ : map_int_to_rat T₂ = (d : ℚ) • θ') (c : d.Coprime p)
    (b : (d : ℚ) • (θ - map_int_to_rat (u (p ^ (2 * i + 1)))) = (p ^ (2 * i + 1) : ℚ) • map_int_to_rat B) (η : Eqv p 3 (α * (θ * α' * θ')) 1) :
    ∃ G, map_int_to_rat G = β * (θ * α' * θ') ∧ congruent_mod_n 3 G 1 := by
  obtain ⟨d₀, A₀, B₀, d0, a₀, b₀, l⟩ := l
  obtain ⟨e, d₁, c₁, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0.ne' p hp.ne_one
  replace c₁ := ((Nat.Prime.coprime_iff_not_dvd hp).2 c₁).symm
  have frame_at_zero_iff : ∀ {k : ℕ}, k.Coprime p → 0 < k := fun h => Nat.pos_of_ne_zero (by rintro rfl; exact hp.ne_one (by simpa using h))
  have z₁ : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (frame_at_zero_iff c₁).ne'
  have z : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (frame_at_zero_iff c).ne'
  have zp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have k : ∀ N, 0 < N → ∃ W, map_int_to_rat (w N) * α = β * map_int_to_rat (u N) + ((N : ℚ) / (p ^ e * d₁)) • map_int_to_rat W := fun N h => (mod_four_characterization (l N h)).imp fun W t => by
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, show map_int_to_rat A₀ = _ from a₀, show map_int_to_rat B₀ = _ from b₀, mul_smul_comm, smul_mul_assoc, ← smul_sub] at t
    rw [div_eq_inv_mul, mul_smul, ← t, Nat.cast_mul, Nat.cast_pow, inv_smul_smul₀ (by positivity), add_sub_cancel]
  have sign_form : β = ((p : ℚ) ^ e * d₁)⁻¹ • map_int_to_rat B₀ := by rw [show map_int_to_rat B₀ = _ from b₀, Nat.cast_mul, Nat.cast_pow, inv_smul_smul₀ (by positivity)]
  have h1 : Eqv p 3 (β * (θ * α' * θ')) 1 := by
    have cN := (two_pow_le_ack_three.mul_left c₁).mul_left (c.pow_left 2)
    obtain ⟨W, t⟩ := k _ (frame_at_zero_iff cN)
    obtain ⟨W', t'⟩ := mod_four_characterization (u1 _ cN)
    refine equiv_trans_inner_product_convergence (equiv_symm_inner_product_convergence ⟨e + i, (B₀ * W' + W) * (T₁ * A₂ * T₂), ?_⟩) (equiv_trans_inner_product_convergence (eqv_mul_left (denominator_clearing_of_int (w (3 * d₁ * d ^ 2))) η)
      (by rw [mul_one, ← norm_one_integral_extension_automorphism]; exact equiv_implies_eqv ((divisor_index_coprime_equiv matrix_to_complex (frame_at_zero_iff cN) ⟨d₁ * d ^ 2, by ring⟩).1 W_cubed_zero)))
    rw [← mul_assoc _ α, ← sub_mul, t, sub_eq_iff_eq_add.1 t', norm_one_integral_extension_automorphism, show matrix_degree_bounded.map_int_to_rat _ = (map_int_to_rat (B₀ * W') + map_int_to_rat W) * map_int_to_rat (T₁ * A₂ * T₂) from
      (mul_integral_extension_automorphism_2 _ _).trans (congrArg (· * _) ((Int.castRingHom ℚ).mapMatrix.map_add _ _)), mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, t₁, t₂, a₂, mul_add β,
      mul_one, add_right_comm, add_sub_cancel_right, sign_form]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, smul_add, smul_smul]
    congr 2 <;> (push_cast; field_simp; ring)
  have h2 : β * (θ * α' * θ') ∈ valuation_subring_matrix v.V n := by
    have triangular_action_conditions := pow_pos hp.pos (e + (2 * i + 1))
    obtain ⟨W, t⟩ := k _ triangular_action_conditions
    obtain ⟨U, s⟩ := inv_apply_2 _ triangular_action_conditions
    obtain ⟨W₂, s⟩ := mod_four_characterization s
    obtain ⟨W₃, r⟩ := mod_four_characterization (wronskian_growth_bound _ _ triangular_action_conditions (pow_dvd_pow p (Nat.le_add_left (2 * i + 1) e)))
    set U₀ := map_int_to_rat (u (p ^ (e + (2 * i + 1))))
    set w₀ := w (p ^ (e + (2 * i + 1)))
    replace t : β * U₀ = map_int_to_rat w₀ * α - (((p ^ (2 * i + 1) : ℕ) : ℚ) / d₁) • map_int_to_rat W := by
      rw [t, eq_sub_iff_add_eq]; congr 2; push_cast; field_simp; ring
    have q : ((p ^ i : ℕ) : ℚ) • β = (map_int_to_rat w₀ * map_int_to_rat A₁ - (((p ^ (3 * i + 1) : ℕ) : ℚ) / d₁) • map_int_to_rat W) * map_int_to_rat U -
        (((p ^ (3 * i + 1) : ℕ) : ℚ) / d₁) • (map_int_to_rat B₀ * map_int_to_rat W₂) := by
      rw [mul_integral_extension_automorphism_2, norm_one_integral_extension_automorphism, sub_eq_iff_comm] at s
      rw [← mul_one β, ← s, mul_sub, ← mul_assoc, t, a₁, show map_int_to_rat B₀ = _ from b₀]
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, smul_sub, smul_smul]
      congr 2; congr 1
      all_goals (push_cast; field_simp; ring)
    have y : θ = U₀ + (p ^ (2 * i + 1) : ℚ) • ((((1 : ℕ) : ℚ) / d) • map_int_to_rat B + map_int_to_rat W₃) := by
      rw [smul_add, smul_comm, ← b, ← Nat.cast_pow, ← r, smul_smul, Nat.cast_one, one_div_mul_cancel z, one_smul]; abel
    have : β * (θ * α' * θ') = (map_int_to_rat w₀ - (((p ^ (i + 1) : ℕ) : ℚ) / d₁) • (map_int_to_rat W * map_int_to_rat A₂) + (((p : ℕ) : ℚ) / (1 : ℕ)) •
        (((p ^ i : ℕ) : ℚ) • β * ((((1 : ℕ) : ℚ) / d) • map_int_to_rat B + map_int_to_rat W₃) * map_int_to_rat A₂)) * ((((1 : ℕ) : ℚ) / d) • map_int_to_rat T₂) := by
      generalize (((1 : ℕ) : ℚ) / d) • map_int_to_rat B + map_int_to_rat W₃ = X at y
      rw [t₂, smul_smul _ (d : ℚ), Nat.cast_one, one_div_mul_cancel z, one_smul, ← mul_assoc, ← mul_assoc, y, mul_add, t, add_mul, sub_mul,
        mul_assoc _ α, twisted_section, mul_one, a₂]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 3; congr 1
      all_goals (push_cast; field_simp; ring)
    rw [this, q]
    exact mul_mem (add_mem (sub_mem (smul_zero_is_zero _) (embed_to_r_vector (inverse_p_less_than_one hp c₁ _) (mul_mem (smul_zero_is_zero _) (smul_zero_is_zero _)))) (embed_to_r_vector (inverse_p_less_than_one hp (Nat.coprime_one_left p) _)
      (mul_mem (mul_mem (sub_mem (mul_mem (sub_mem (mul_mem (smul_zero_is_zero _) (smul_zero_is_zero _)) (embed_to_r_vector (inverse_p_less_than_one hp c₁ _) (smul_zero_is_zero _))) (smul_zero_is_zero _)) (embed_to_r_vector (inverse_p_less_than_one hp c₁ _)
        (mul_mem (smul_zero_is_zero _) (smul_zero_is_zero _)))) (add_mem (embed_to_r_vector (inverse_p_less_than_one hp c _) (smul_zero_is_zero _)) (smul_zero_is_zero _))) (smul_zero_is_zero _)))) (embed_to_r_vector (inverse_p_less_than_one hp c _) (smul_zero_is_zero _))
  obtain ⟨j, Z, t⟩ := id h1
  choose G hG using fun a b => cauchy_seq_rat_is_int hp v (z := 3 * Z a b) j _ ((congrFun₂ t a b).trans (by simp)) (matrix_valuation_subring_mem_iff.1 ((valuation_subring_matrix v.V n).sub_mem h2 (one_mem _)) a b)
  have : map_int_to_rat (of G + 1) = β * (θ * α' * θ') := ((Int.castRingHom ℚ).mapMatrix.map_add _ _).trans
    (eq_sub_iff_add_eq.1 (Matrix.ext fun a b => (hG a b).symm.trans (by rw [map_one])))
  exact ⟨_, this, eqv_implies_divisibility two_pow_le_ack_three (by rwa [this, norm_one_integral_extension_automorphism])⟩
theorem homomorphism_unit_property_rational_embedding_idempotent {G : sq_matrix D.n ℤ} (h : D.Hom D (map_int_to_rat G)) (c : congruent_mod_n 3 G 1) : D.matroid_isomorphism D (map_int_to_rat G) := ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2
  (Ne.isUnit fun z => by
    have := congrArg det (congruent_mod_N_iff_map_zmod.1 c)
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_one, det_one,
      Int.cast_eq_zero.1 ((Int.cast_det G).trans z), map_zero] at this
    exact absurd this (by decide)))).trans (Fintype.card_fin _), rfl, h⟩
theorem equivalence_relation_preservation (fn : homomorphism_compatibility) (hp : p.Prime) {C : D.galois_descent_data_approximation_admissibility} {σ c u δ} (n : C.is_Galois_equivariant_pair σ c c u) (h : D.Hom D δ) (f : transpose_2 δ c = c)
    (u1 : ∀ M : ℕ, M.Coprime p → congruent_mod_n M (u M) 1) : canonical_submodule_pair u u δ δ := by
  obtain ⟨β, -, ⟨d, A, B, d0, a, -, l⟩, -⟩ := fn D D C C σ δ c c c u u h n (f.symm ▸ n : C.is_Galois_equivariant_pair σ (transpose_2 δ c) c u)
  obtain rfl : A = B := sub_eq_zero.1 (Matrix.ext fun i j => by
    have c := u1 (p * ((A - B) i j).natAbs + 1) (by simp)
    have := relation_M_transitive (approx_cong_mul (relation_M_symmetric c) congruent_mod_N_refl) (relation_M_transitive (l _ (Nat.succ_pos _)) (approx_cong_mul congruent_mod_N_refl c))
    rw [Matrix.one_mul, Matrix.mul_one] at this
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (this i j) (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hp.pos)))
  exact ⟨d, A, A, d0, a, a, l⟩
theorem valuation_bound_from_membership_valuation_subring_matrix_properties_2 (t1 : ring_homomorphism_properties) {C : D.galois_descent_data_approximation_admissibility} {σ c u} (b : growth_param_conditions D c 𝔱) (n : C.is_Galois_equivariant_pair σ c c u) : ∀ a ∈ 𝔱, transfer_structure_congruence.germ_data_structure u a a := fun a m => by
  have e : cast_vec_int_to_rat (fun i => (((∏ i, (a i).den : ℕ) : ℚ) * a i).num) = ((∏ i, (a i).den : ℕ) : ℚ) • a := funext fun i =>
    Rat.coe_int_num_of_den_eq_one (den_divisibility (by simp) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  refine ⟨_, _, _, Finset.prod_pos fun i _ => (a i).pos, e, e, fun N h i => t1 D C σ c u n _ ?_ N i h⟩
  rw [e]
  refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ int_to_rat_coe _ = 0) ?_ (by simp [ad_zero_simultaneous_diagonalization_lie])
    (fun _ _ _ _ s t => by rw [ad_additive_adjoint_structure_constants, add_mulVec, s, t, add_zero]) (fun _ _ _ s => by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, s, smul_zero]) b.1.2.2
  rintro _ ⟨x, r, rfl⟩
  have : ad D.L ℝ (int_to_rat_coe x) = (ad D.L ℚ x).map (Rat.castHom ℝ) := by ext; simp [ad, int_to_rat_coe, Matrix.sum_apply]
  exact funext fun j => (this ▸ ((Rat.castHom ℝ).map_mulVec _ _ j).symm :
    _ = Rat.castHom ℝ _).trans (by rw [(b.2.1 x).1 r _ (𝔱.smul_mem _ m)]; simp)
theorem scalar_action_fixes_span {θ : sq_matrix D.n ℚ} (h : ∀ a ∈ 𝔱, θ *ᵥ a = a) {x} (m : x ∈ cons_bit 𝔱) : le_pow_base_bound θ *ᵥ x = x :=
  (Submodule.span_le (p := LinearMap.eqLocus (le_pow_base_bound θ).mulVecLin .id)).2 (by
    rintro _ ⟨a, r, rfl⟩
    exact funext fun j => by simpa [unit_conjugate, int_to_rat_coe, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (h a r) j)) m
theorem existence_of_dual_basis_decomposition {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (vec_2 n ℂ)) (a : ∀ i j, IsAlgebraic ℚ (e i j)) : ∃ N : ι → Fin n → ℂ,
    (∀ i b, IsAlgebraic ℚ (N i b)) ∧ ∀ (Δ : sq_matrix n ℂ) a b, Δ a b = ∑ i, (Δ *ᵥ e i) a * N i b := by
  let ε := e.indexEquiv (Pi.basisFun ℂ (Fin n))
  let M : sq_matrix n algebraic_closure_Q_in_C := of fun b j => ⟨e (ε.symm j) b, mem_algebraicClosure_iff.2 (a _ _)⟩
  have u := (isUnit_iff_isUnit_det ((algebraMap algebraic_closure_Q_in_C ℂ).mapMatrix M)).1 (linearIndependent_cols_iff_isUnit.1
    (e.linearIndependent.comp _ ε.symm.injective))
  rw [← RingHom.map_det] at u
  refine ⟨fun i b => M⁻¹ (ε i) b, fun i b => mem_algebraicClosure_iff.1 (M⁻¹ (ε i) b).2, fun Δ a b => ?_⟩
  conv_lhs => rw [← mul_one Δ, ← map_one (algebraMap algebraic_closure_Q_in_C ℂ).mapMatrix, ← mul_nonsing_inv M (Ne.isUnit fun z => u.ne_zero
    (by rw [z, map_zero])), map_mul, ← mul_assoc, mul_apply, ← ε.sum_comp]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun j => (Δ *ᵥ e j) a * _) (ε.symm_apply_apply i)
theorem matrix_vec_mul_filtration {A : sq_matrix n ℂ} {x : vec_2 n ℂ} (h : ∀ a b, V.valuation (A a b) < 1) (k : ∀ a, x a ∈ V) (a) : V.valuation ((A *ᵥ x) a) < 1 :=
  V.valuation.map_sum_lt (s := .univ) (f := fun b => A a b * x b) one_ne_zero fun b _ => (map_mul _ _ _).trans_lt
    (mul_lt_one_of_lt_of_le (h a b) ((V.valuation_le_one_iff _).2 (k b)))
theorem eigenvalue_valuation_approximation {A P : sq_matrix n ℂ} {l : Fin n → ℂ} {ω : ℂ} (u : P.det ≠ 0) (e : A * P = P * diagonal l)
    (h : ∀ b c, V.valuation (A b c - if b = c then ω else 0) < 1) (j) : V.valuation (l j - ω) < 1 := by
  obtain ⟨b, -, m⟩ := Finset.univ.exists_max_image (fun b => V.valuation (P b j)) ⟨j, Finset.mem_univ _⟩
  have z : P b j ≠ 0 := fun z => u (det_eq_zero_of_column_eq_zero j fun a => by simpa [z] using m a (Finset.mem_univ _))
  have := matrix_vec_mul_filtration (A := of fun b c => A b c - if b = c then ω else 0) (x := fun a => P a j / P b j) h (fun a =>
    (V.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (m a (Finset.mem_univ _)) zero_le)) b
  have e := congrFun₂ e b j
  rw [mul_diagonal, mul_apply] at e
  convert this using 2
  simp [mulVec, dotProduct, sub_mul, ← mul_div_assoc, sub_div, ← Finset.sum_div, e, z]
variable (ρ : triangular_group_structure D 𝔱)
theorem sl2f_apply_one_point (k) : ad D.L ℂ (Complex.I • unit_conjugate D.y₀) *ᵥ ρ.e k = (if k.1 ∈ Set.range ρ.J then 1 - (k.2.1 : ℂ) else 0) • ρ.e k := by
  rw [ρ.specialized_chart_implication, ad_finset_sum, sum_mulVec]
  simp only [ρ.wt, ← Finset.sum_smul]
  split_ifs with h
  · obtain ⟨j, h⟩ := h; simp [← h]
  · rw [Finset.sum_eq_zero fun j _ => if_neg fun z => h ⟨j, z⟩]
theorem omega_matrix_def (k) : D.embed_right_real D.y₀ *ᵥ ρ.e k = (-Complex.I * if k.1 ∈ Set.range ρ.J then 1 - (k.2.1 : ℂ) else 0) • ρ.e k := by
  rw [mul_smul, ← sl2f_apply_one_point, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, smul_smul]; simp [data_bundle_almost_complex_lattice_automorphic.embed_right_real]
theorem span_eps_image {k : Fin ρ.r × Fin 3} (h : k.1 ∉ Set.range ρ.J) : def_null_condition D (ρ.e k) := fun y m => by
  obtain ⟨Ω, c, s⟩ := central_element_exists (e := ρ.e) ρ.wt fun σ => if σ = k.1 then 1 else 0
  have q : Ω * Ω = Ω := eigenvector_separation ρ.e fun j => by rw [← mulVec_mulVec, s, mulVec_smul, s]; split_ifs <;> simp
  have wronskian_growth_bound : ∀ y ∈ D.X, D.embed_right_real y ^ 3 = -D.embed_right_real y := fun y m => ad_left_cubed_is_neg_self (connectedComponentIn_subset _ _ m)
  have z : ∀ y ∈ D.X, (1 + Ω * D.embed_right_real y ^ 2) * (Ω * D.embed_right_real y) = 0 := fun y m => by
    rw [add_mul, one_mul, mul_assoc, ← mul_assoc _ Ω, ← ((show Commute Ω (D.embed_right_real y) from c _).pow_right 2).eq, mul_assoc, ← pow_succ, wronskian_growth_bound y m,
      ← mul_assoc, q, mul_neg, add_neg_cancel]
  have i_e_anticommutation : ∀ y ∈ D.X, (1 + Ω * D.embed_right_real y ^ 2) * (1 + Ω * D.embed_right_real y ^ 2) = 1 + Ω * D.embed_right_real y ^ 2 := fun y m => by
    rw [mul_add, mul_one, add_eq_left]; nth_rw 2 [pow_two]; rw [← mul_assoc Ω, ← mul_assoc, z y m, zero_mul]
  let f : vec_2 D.n ℝ → ℂ := fun y => (1 + Ω * D.embed_right_real y ^ 2).det
  have : det _ = det _ := isPreconnected_connectedComponentIn.constant_of_mapsTo (f := f)
    (Set.toFinite ({0, 1} : Set ℂ)).isDiscrete (Continuous.continuousOn (by unfold f data_bundle_almost_complex_lattice_automorphic.embed_right_real ad unit_conjugate; fun_prop)) (fun y m =>
      IsIdempotentElem.iff_eq_zero_or_one.1 ((det_mul _ _).symm.trans (congrArg det (i_e_anticommutation y m)))) m
    (mem_connectedComponentIn D.mem)
  have z₀ : Ω * D.embed_right_real D.y₀ = 0 := eigenvector_separation ρ.e fun j => by
    rw [← mulVec_mulVec, omega_matrix_def, mulVec_smul, s, zero_mulVec]
    by_cases t : j.1 = k.1
    · rw [t, if_neg h, mul_zero, zero_smul]
    · rw [if_neg t, zero_smul, smul_zero]
  rw [pow_two (D.embed_right_real D.y₀), ← mul_assoc, z₀, zero_mul, add_zero, det_one] at this
  have := ((isUnit_iff_isUnit_det _).2 (this ▸ isUnit_one)).mul_right_eq_zero.1 (z y m)
  rw [← one_smul ℂ (ρ.e k), ← if_pos (t := (1 : ℂ)) (e := 0) (rfl : k.1 = k.1), ← s, mulVec_mulVec, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← c]
  exact (congrArg (· *ᵥ _) this).trans (zero_mulVec _)
theorem height_of_nat_inv_le_two {g g' : sq_matrix D.n ℂ} (a : parabolic_automorphism_structure D.L g) (e : g * g' = 1) {σ} {l l' : ℂ} (h : g *ᵥ ρ.e (σ, 0) = l • ρ.e (σ, 0))
    (h' : g *ᵥ ρ.e (σ, 2) = l' • ρ.e (σ, 2)) : l * l' = 1 := by
  have z : ρ.e (σ, 0) ⬝ᵥ transpose_relation D.L ℂ *ᵥ ρ.e (σ, 2) ≠ 0 := fun z => ρ.e.ne_zero (σ, 0) ((nondegenerate_of_det_ne_zero
    (M_nonsingular (R := ℂ) D.mem)).eq_zero_of_ortho fun w => (toLinearMap₂'_apply' _ _ w).symm.trans (LinearMap.congr_fun (ρ.e.ext
      (f₂ := 0) fun ⟨τ, t⟩ => by
      have := ad_skew_orthogonality (L := D.L) (ρ.e (σ, 1)) (ρ.e (σ, 0)) (ρ.e (τ, t))
      rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero] at this
      rw [toLinearMap₂'_apply']
      refine this.elim (fun q => ?_) id
      obtain rfl | r := eq_or_ne σ τ
      · fin_cases t
        · norm_num at q
        · norm_num at q
        · exact z
      · simp [r] at q) w))
  have := congrArg (fun K => ρ.e (σ, 0) ⬝ᵥ K *ᵥ ρ.e (σ, 2)) (a.transpose_relation e)
  simp only [← mulVec_mulVec] at this
  rw [dotProduct_mulVec _ gᵀ, vecMul_transpose, h, h', smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul] at this
  exact (mul_eq_right₀ z).1 this
theorem fin {U g g' : sq_matrix D.n ℂ} {l : Fin ρ.r → ℂ} {ω : ℂ} (ev : ∀ k a, ρ.e k a ∈ V) (c : ∀ a b, V.valuation ((U - g) a b) < 1)
    (a : parabolic_automorphism_structure D.L g) (e : g * g' = 1) (f : ∀ σ, g *ᵥ ρ.e (σ, 1) = ρ.e (σ, 1)) (h : ∀ σ, g *ᵥ ρ.e (σ, 0) = l σ • ρ.e (σ, 0))
    (w : ∀ j, V.valuation (l (ρ.J j) - ω) < 1) (w_of_EE_identity : V.valuation ω = 1)
    (o : ∀ x, (∀ a, x a ∈ V) → def_null_condition D x → ∀ a, V.valuation (((1 - U) *ᵥ x) a) < 1) (k b) :
    V.valuation (((U - (1 + (ω - 1) • D.pm D.y₀ + (ω⁻¹ - 1) • D.filter_add_step D.y₀)) *ᵥ ρ.e k) b) < 1 := by
  have q : ∀ t : ℂ, D.embed_right_real D.y₀ *ᵥ ρ.e k = (-Complex.I * t) • ρ.e k → (1 + (ω - 1) • D.pm D.y₀ + (ω⁻¹ - 1) • D.filter_add_step D.y₀) *ᵥ ρ.e k =
      (1 + (ω - 1) * (t ^ 2 + t) / 2 + (ω⁻¹ - 1) * (t ^ 2 - t) / 2) • ρ.e k := fun t s => by
    simp only [data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.filter_add_step, add_mulVec, sub_mulVec, smul_mulVec, neg_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, s, mulVec_smul]
    match_scalars
    linear_combination (-((ω - 1) * (t ^ 2 + t) + (ω⁻¹ - 1) * (t ^ 2 - t)) / 2) * Complex.I_mul_I
  rw [sub_mulVec, q _ (omega_matrix_def ρ k)]
  split_ifs with r
  · obtain ⟨l', s⟩ := group_element_eigenvalue (e := ρ.e) ρ.wt a f k
    rw [← sub_add_sub_cancel _ (g *ᵥ ρ.e k), ← sub_mulVec, s, ← sub_smul]
    refine V.valuation.map_add_lt (matrix_vec_mul_filtration c (ev k) b) ((map_mul _ _ _).trans_lt
      (mul_lt_one_of_lt_of_le ?_ ((V.valuation_le_one_iff _).2 (ev k b))))
    obtain ⟨_, t⟩ := k
    obtain ⟨j, rfl⟩ := r
    have y := fun t => smul_left_injective ℂ (ρ.e.ne_zero (ρ.J j, t))
    fin_cases t
    · convert w j using 2
      rw [y _ (s.symm.trans (h _))]; simp; ring
    · rw [y _ (s.symm.trans ((f _).trans (one_smul ℂ _).symm))]; simp
    · have z := (V.valuation.map_eq_of_sub_lt (w_of_EE_identity ▸ w j)).trans w_of_EE_identity
      have z' := V.valuation.ne_zero_iff.1 (z ▸ one_ne_zero)
      have h_inductive_2 := V.valuation.ne_zero_iff.1 (w_of_EE_identity ▸ one_ne_zero)
      convert (show V.valuation (-(l (ρ.J j) - ω) / (l (ρ.J j) * ω)) < 1 by
        rw [map_div₀, map_mul, z, w_of_EE_identity, Valuation.map_neg, mul_one, div_one]; exact w j) using 2
      rw [eq_inv_of_mul_eq_one_right (height_of_nat_inv_le_two ρ a e (h _) s)]; norm_num; field_simp
  · have := o _ (ev k) (span_eps_image ρ r) b
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, Valuation.map_sub_swap] at this
    simpa using this

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.monic_weighted_homogeneous_structure
