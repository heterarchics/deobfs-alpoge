import Proofs.lagrange_eq_equivalence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
open Matrix data_bundle_almost_complex_lattice_automorphic K
open frobenius_lift_framework (map_int_to_rat)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound multiplicative_submultiplicative has_good_index refined_local_solution_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p d n M : ℕ} {y y' y'' z z' : vec_2 D.n ℝ} {α β : sq_matrix D.n ℚ} {a b u v : sq_matrix D.n (contraction_like_map p)}
  {τ τ₂ : ℂ ≃+* ℂ} {w w' : ℕ → sq_matrix D.n ℤ}
theorem congruent_mod_iff_zmod_map_eq {A B : sq_matrix n ℤ} : congruent_mod_n M A B ↔ (Int.castRingHom (ZMod M)).mapMatrix A = (Int.castRingHom (ZMod M)).mapMatrix B :=
  ⟨fun h => Matrix.ext fun i j => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).2 (h i j)).symm,
    fun h i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun₂ h i j).symm⟩
theorem congruent_implies_prime_congruence {A B : sq_matrix n ℤ} (h : congruent_mod_n M A B) : p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p (map_int_to_rat A)) (semiconj_map p (map_int_to_rat B)) := fun i j q => by
  obtain ⟨z, e⟩ := h i j
  rw [show (semiconj_map p (map_int_to_rat A) - semiconj_map p (map_int_to_rat B)) i j q = (((A - B) i j : ℤ) : ℚ_[q.1.1]) by simp [semiconj_map, map_int_to_rat], e, Int.cast_mul, norm_mul,
    Int.cast_natCast]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
theorem p_adic_seq_mul (h : structure_good_function w a) (h' : structure_good_function w' b) : structure_good_function (fun N => w N * w' N) (a * b) := fun M m c => by
  have := relation_M_transitive (rel_mul_left (fun _ => int_reduction_norm_bounded (w M)) (h' M m c)) (rel_mul_right (fun _ => h'.int) (h M m c))
  rwa [← map_preserves_multiplication_p_adic_valuation_galois_2, ← show map_int_to_rat _ = _ * matrix_degree_bounded.map_int_to_rat _ from mul_integral_extension_automorphism_2 _ _] at this
theorem adic_limit_congruence (h : structure_good_function w a) (k : ∀ N, 0 < N → congruent_mod_n N (w' N) (w N)) : structure_good_function w' a := fun M m c => relation_M_transitive (congruent_implies_prime_congruence (k M m)) (h M m c)
theorem map_smul_rational (c : ℚ) (α : sq_matrix n ℚ) : semiconj_map p (c • α) = to_rat_alg_hom p c • semiconj_map p α := Matrix.ext fun i j => map_mul (to_rat_alg_hom p) c (α i j)
theorem scalar_multiple_transfer (l : canonical_submodule_pair w w' α β) (m : C.is_Galois_equivariant_pair τ y y' w) (h : ∃ A, map_int_to_rat A = (d : ℚ) • α) : ∃ B, map_int_to_rat B = (d : ℚ) • β := by
  obtain ⟨d₀, A, B, d0, e, e', l⟩ := l
  obtain ⟨A', h⟩ := h
  obtain ⟨i, -, hi⟩ := C.inv _ _ _ _ m
  have z : ∀ (k : ℕ) (A : sq_matrix D.n ℤ), map_int_to_rat (k • A) = (k : ℚ) • map_int_to_rat A := fun k A =>
    (map_nsmul (Int.castRingHom ℚ).mapMatrix k A).trans (Nat.cast_smul_eq_nsmul ℚ k _).symm
  have s : d • A = d₀ • A' := norm_injective (by rw [z, z, h, show map_int_to_rat A = _ from e, smul_comm])
  have t := congruent_mod_iff_zmod_map_eq.1 (hi d₀ d0)
  have t' := congruent_mod_iff_zmod_map_eq.1 (l d₀ d0)
  rw [map_mul, map_one, mul_eq_one_comm] at t
  rw [map_mul, map_mul] at t'
  have : congruent_mod_n d₀ (d • B) 0 := congruent_mod_iff_zmod_map_eq.2 (by
    rw [map_zero, map_nsmul, ← mul_one (RingHom.mapMatrix _ B), ← t, ← mul_assoc, ← t', ← smul_mul_assoc, ← mul_smul_comm, ← map_nsmul, s,
      map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod d₀), ZMod.natCast_self, zero_smul, mul_zero, zero_mul])
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using this
  refine ⟨of Z, smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne' : (d₀ : ℚ) ≠ 0) ?_⟩
  change (d₀ : ℚ) • _ = (d₀ : ℚ) • _
  rw [smul_comm, ← e', ← z]
  exact (congrArg map_int_to_rat (Matrix.ext fun i j => (nsmul_eq_mul _ _).trans ((one_point_weighted_sum_probabilistic_independence_bounds i j).symm.trans (sub_zero _)))).trans (z d B)
variable (C τ y y' u) in
def is_admissible_triple_idempotent_eigenvalue_bounds : Prop := u ∈ unit_approximation_set D p 3 ∧ ∃ w, C.is_Galois_equivariant_pair τ y y' w ∧ structure_good_function w u
theorem is_admissible_triple_idempotent_eigenvalue_bounds.X (h : is_admissible_triple_idempotent_eigenvalue_bounds C y y' u τ) : y ∈ D.X ∧ y' ∈ D.X := let ⟨_, _, m, _⟩ := h; ⟨(C.wf _ _ _ _ m).1, (C.wf _ _ _ _ m).2.1⟩
variable [Fact p.Prime]
theorem is_admissible_triple_idempotent_eigenvalue_bounds.mul (h : is_admissible_triple_idempotent_eigenvalue_bounds C y y' u τ) (h' : is_admissible_triple_idempotent_eigenvalue_bounds C y' y'' v τ₂) : is_admissible_triple_idempotent_eigenvalue_bounds C y y'' (v * u) (τ.trans τ₂) :=
  let ⟨k, _, m, l⟩ := h; let ⟨k', _, m', l'⟩ := h'; ⟨modular_set_mul_closed k' k, _, C.mul _ _ _ _ _ _ _ m m', p_adic_seq_mul l' l⟩
theorem is_admissible_triple_idempotent_eigenvalue_bounds.split (preserves_mem : ∀ y y' w, C.is_Galois_equivariant_pair τ₂ y y' w → ∃ u ∈ unit_approximation_set D p 3, structure_good_function w u) (h : is_admissible_triple_idempotent_eigenvalue_bounds C y y' u τ) (m : C.is_Galois_equivariant_pair (τ.trans τ₂) y y'' w) :
    ∃ v, is_admissible_triple_idempotent_eigenvalue_bounds C y' y'' v τ₂ ∧ structure_good_function w (v * u) := by
  obtain ⟨-, w₁, m₁, l⟩ := h
  obtain ⟨i, inverse_right_mul_eq_one, hi⟩ := C.inv _ _ _ _ m₁
  have := C.mul _ _ _ _ _ _ _ inverse_right_mul_eq_one m
  rw [show τ.symm.trans (τ.trans τ₂) = τ₂ from RingEquiv.ext fun x => by simp] at this
  obtain ⟨v, k, l'⟩ := preserves_mem _ _ _ this
  exact ⟨v, ⟨k, _, this, l'⟩, adic_limit_congruence (p_adic_seq_mul l' l) fun N h => congruent_mod_iff_zmod_map_eq.2 (by
    rw [mul_assoc, map_mul, congruent_mod_iff_zmod_map_eq.1 (hi N h), map_one, mul_one])⟩
variable (e : p_adic_data_structure D C p)
structure hypothesis_structure_nonzero_weights (τ : ℂ ≃+* ℂ) (τ' : e.w.V →+* e.w.V) : Prop where
  co : ∀ x, (τ' x : ℂ) = τ x
  nu : ∀ a, e.v.ν (τ a) = e.v.ν a
  main_bounded_result : τ (C.ζ 3) = C.ζ 3
  preserves_mem : ∀ y y' w, C.is_Galois_equivariant_pair τ y y' w → ∃ u ∈ unit_approximation_set D p 3, structure_good_function w u
  sg : ∀ c ∈ e.𝒜 3, ∀ c' ∈ e.𝒜 3, ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : sq_matrix e.s.N ℂ), multiplier_structure D D d α → c.is_pull_family x y E →
    c'.is_pull_family x₁ (transpose_2 α y) E₁ → is_admissible_triple_idempotent_eigenvalue_bounds C y y' u τ → is_admissible_triple_idempotent_eigenvalue_bounds C (transpose_2 α y) (transpose_2 β y') u₁ τ → semiconj_map p β * u = u₁ * semiconj_map p α → c.is_pull_family (τ'.comp x) y' E' →
    c'.is_pull_family (τ'.comp x₁) (transpose_2 β y') E₁' → E₁ * le_pow_base_bound α = k * E → E₁' * le_pow_base_bound β = k.map τ * E'
  sp : ∀ M, 0 < M → M.Coprime p → ∀ y y' z z' (u v : sq_matrix D.n (contraction_like_map p)), is_admissible_triple_idempotent_eigenvalue_bounds C y y' u τ → is_admissible_triple_idempotent_eigenvalue_bounds C z z' v τ → p_adic_approximation_p_adic_valuation_galois_2 (3 * M) u v →
    multiplicative_submultiplicative e.w C (3 * M) 0 y z → multiplicative_submultiplicative e.w C (3 * M) 0 y' z'
variable {e} {τ' τ₂' : e.w.V →+* e.w.V}
theorem hypothesis_structure_nonzero_weights.ex (G : hypothesis_structure_nonzero_weights e τ τ') (h : y ∈ D.X) : ∃ y', ∃ u : sq_matrix D.n (contraction_like_map p), is_admissible_triple_idempotent_eigenvalue_bounds C y y' u τ :=
  let ⟨y', w, m, _⟩ := (C.ex 3 τ three_pos dvd_rfl G.main_bounded_result).1 y h; let ⟨u, k, l⟩ := G.preserves_mem _ _ _ m; ⟨y', u, k, w, m, l⟩
theorem hypothesis_structure_nonzero_weights.on (G : hypothesis_structure_nonzero_weights e τ τ') {c : refined_local_solution_data e.w C e.s 3} (m : c ∈ e.𝒜 3) {x E} (o : c.is_pull_family x y E) (h : is_admissible_triple_idempotent_eigenvalue_bounds C y y' u τ) :
    ∃ E', c.is_pull_family (τ'.comp x) y' E' := by
  obtain ⟨-, w, h, -⟩ := h
  obtain ⟨-, X', s, s0, hs⟩ := (C.ex 3 τ three_pos dvd_rfl G.main_bounded_result).2 _ _ _ h (C.wf _ _ _ _ h).2.2.1
  obtain ⟨z, F, o'⟩ := e.full_system_cond.all c m (τ'.comp x)
  obtain ⟨i, f, co, -⟩ := e.full_system_cond.fn 3 c m
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o
  obtain ⟨⟨X, n', -⟩, t'⟩ := co _ _ _ o'
  have n1 := τ.map_ne_zero_iff.2 n
  obtain ⟨γ, g, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y' X' z X).1 ⟨C.θ 3 z i / (τ (C.θ 3 y i) * s),
    div_ne_zero n' (mul_ne_zero n1 s0), funext fun j => by
      have := (t' j).symm.trans ((G.co _).trans (congrArg τ (t j)))
      rw [map_div₀, div_eq_iff n'] at this
      rw [hs, this, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp⟩
  exact ⟨_, congruence_group_action_mul g o'⟩
theorem relation_preserved_under_automorphism (co : ∀ x, (τ' x : ℂ) = τ x) (nu : ∀ a, e.v.ν (τ a) = e.v.ν a) {R : Type} [CommRing R] {x x' : R →+* e.w.V}
    (h : bounded_integer_matrix_independent_structure x x') : bounded_integer_matrix_independent_structure (τ'.comp x) (τ'.comp x') := fun f => e.toLoc.lower_tail_sup.2 (by
  rw [RingHom.comp_apply, RingHom.comp_apply, co, co, ← map_sub, nu]; exact e.toLoc.lower_tail_sup.1 (h f))
variable (h3 : 3 < p)
include h3
theorem injective_idempotent_eigenvalue_bounds (h : structure_good_function w a) (h' : structure_good_function w b) : a = b := prime_gt_three_implies_equal hasDerivAt_product_scaled h3 fun M l => relation_M_transitive (relation_M_symmetric (h M l.1 l.2.2)) (h' M l.1 l.2.2)
theorem hypothesis_structure_nonzero_weights.admissible_from_relation (G : hypothesis_structure_nonzero_weights e τ τ') (m : C.is_Galois_equivariant_pair τ y y' w) (l : structure_good_function w u) : is_admissible_triple_idempotent_eigenvalue_bounds C y y' u τ :=
  let ⟨_, k, l'⟩ := G.preserves_mem _ _ _ m; ⟨injective_idempotent_eigenvalue_bounds h3 l' l ▸ k, w, m, l⟩
theorem hypothesis_structure_nonzero_weights.linear_combination_of_evaluations (G : hypothesis_structure_nonzero_weights e τ τ') (m : 0 < M) (c : M.Coprime p) (h : is_admissible_triple_idempotent_eigenvalue_bounds C y y' u τ) (X : z ∈ D.X) :
    ∃ z' v, is_admissible_triple_idempotent_eigenvalue_bounds C z z' v τ ∧ p_adic_approximation_p_adic_valuation_galois_2 (3 * M) v u := by
  obtain ⟨-, w, h, l⟩ := h
  have m' : 0 < 3 * M := by omega
  obtain ⟨_, -, t⟩ := C.lin _ _ _ _ _ m' (Dvd.intro M rfl) h
  obtain ⟨z', w', h', s⟩ := (t z X).1
  obtain ⟨v, k, l'⟩ := G.preserves_mem _ _ _ h'
  have c' := (abs_le_one_cases h3).mul_left c
  exact ⟨z', v, ⟨k, _, h', l'⟩, relation_M_transitive (relation_M_symmetric (l' _ m' c')) (relation_M_transitive (congruent_implies_prime_congruence s) (l _ m' c'))⟩
theorem cross_relation_scalar (l : canonical_submodule_pair w w' α β) (h : structure_good_function w u) (h' : structure_good_function w' v) : semiconj_map p β * u = v * semiconj_map p α := by
  obtain ⟨d, A, B, d0, e, e', l⟩ := l
  have k : ∀ A : sq_matrix D.n ℤ, structure_good_function (fun _ => A) (semiconj_map p (map_int_to_rat A)) := fun _ _ _ _ => congruent_mod_N_refl
  have := injective_idempotent_eigenvalue_bounds h3 (p_adic_seq_mul h' (k A)) (adic_limit_congruence (p_adic_seq_mul (k B) h) l)
  have n : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  rw [← inv_smul_smul₀ n α, ← inv_smul_smul₀ n β, ← e, ← e', map_smul_rational, map_smul_rational, smul_mul_assoc, mul_smul_comm]
  exact congrArg (_ • ·) this.symm
variable (fn : homomorphism_compatibility)
include fn
theorem admissible_beta_existence (hk : multiplier_structure D D d α) (h : is_admissible_triple_idempotent_eigenvalue_bounds C y y' u τ) (h' : is_admissible_triple_idempotent_eigenvalue_bounds C (transpose_2 α y) z' v τ) :
    ∃ β, multiplier_structure D D d β ∧ z' = transpose_2 β y' ∧ semiconj_map p β * u = v * semiconj_map p α := by
  obtain ⟨k, w, m, l⟩ := h
  obtain ⟨-, w', m', l'⟩ := h'
  obtain ⟨d0, -, h1, h2, h4, h5⟩ := iff_integral_extension_automorphism.1 hk
  obtain ⟨β, g, s, t⟩ := fn D D C C τ α y y' z' w w' h1 m m'
  obtain ⟨β', g', s', -⟩ := fn D D C C τ α⁻¹ _ z' y' w' w h2 m' (by
    rwa [show _ *ᵥ _ = y from (hom_composition_action α⁻¹ α y).symm.trans (by rw [left_inv_2 hk, hom_identity_action])])
  have q := cross_relation_scalar h3 s l l'
  have i : β' * β = 1 := embedding_rat_injective (cancel_mul_left h3 k.1 (by
    rw [map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc, q, ← mul_assoc, cross_relation_scalar h3 s' l' l, mul_assoc, inv_det_mul_det_eq_one hk, map_preserves_one_p_adic_valuation_galois_2, mul_one, one_mul]))
  obtain rfl := inv_eq_left_inv i
  exact ⟨β, iff_integral_extension_automorphism.2 ⟨d0, mul_eq_one_comm.1 i, g, g', scalar_multiple_transfer s m h4, scalar_multiple_transfer s' m' h5⟩, t, q⟩
theorem admissible_pair_relation (t : good_homomorphism_data y a z b) (h : is_admissible_triple_idempotent_eigenvalue_bounds C y y' u τ) (h' : is_admissible_triple_idempotent_eigenvalue_bounds C z z' v τ) : good_homomorphism_data y' (u * a) z' (v * b) := by
  obtain ⟨d, α, c, hk, rfl, rfl⟩ := t
  obtain ⟨β, g, s, q⟩ := admissible_beta_existence h3 fn hk h h'
  exact ⟨d, β, c, g, s, by rw [← mul_assoc, ← q, mul_assoc]⟩
theorem galois_data_construction (f : e.w.near_frobenius_condition τ ∨ e.w.valuation_ring_contraction τ) (co : ∀ x, (τ' x : ℂ) = τ x) (nu : ∀ a, e.v.ν (τ a) = e.v.ν a)
    (preserves_mem : ∀ y y' w, C.is_Galois_equivariant_pair τ y y' w → ∃ u ∈ unit_approximation_set D p 3, structure_good_function w u) : hypothesis_structure_nonzero_weights e τ τ' := by
  refine ⟨co, nu, (e.M_of.fix τ f).1, preserves_mem, ?_, ?_⟩
  · rintro c m c' m' d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk o o₁ ⟨j, w, h, l⟩ ⟨-, w₁, h₁, l₁⟩ q
    obtain ⟨β', -, s, -⟩ := fn D D C C τ α y y' _ w w₁ hk.2.1 h h₁
    obtain rfl := embedding_rat_injective (cancel_mul_left h3 j.1 ((cross_relation_scalar h3 s l l₁).trans q.symm))
    exact e.full_system_cond.sg τ τ' f co c m c' m' d α _ x x₁ y y' w w₁ E E₁ E' E₁' k hk o o₁ h h₁ s
  rintro M m c y y' z z' u v ⟨-, w, h, l⟩ ⟨-, w', h', l'⟩ q s
  obtain ⟨a, admissible_from_relation, x, E, o⟩ := e.full_system_cond.cover M y c (approximation_implies_convergence s)
  obtain ⟨x', E', o', n⟩ := existence_of_close_ring_hom o s
  obtain ⟨b, -, ι, -, -, t⟩ := e.full_system_cond.sig τ τ' _ y y' w f co h a admissible_from_relation
  have m' : 0 < 3 * M := by omega
  have c' := (abs_le_one_cases h3).mul_left c
  obtain ⟨_, r⟩ := t x y E y' w o h (congruent_mod_iff_zmod_map_eq.2 rfl)
  obtain ⟨_, r'⟩ := t x' z E' z' w' o' h' (eqv_implies_congruent_mod m' c' (relation_M_transitive (l' _ m' c') (relation_M_symmetric (relation_M_transitive (l _ m' c') q))))
  exact good_theta_instance r r' fun f => relation_preserved_under_automorphism co nu n _
theorem hypothesis_structure_nonzero_weights.comp (G : hypothesis_structure_nonzero_weights e τ τ') (G' : hypothesis_structure_nonzero_weights e τ₂ τ₂') : hypothesis_structure_nonzero_weights e (τ.trans τ₂) (τ₂'.comp τ') := by
  have sp : ∀ {y y' y'' : vec_2 D.n ℝ} {u v : sq_matrix D.n (contraction_like_map p)}, is_admissible_triple_idempotent_eigenvalue_bounds C y y' u τ → is_admissible_triple_idempotent_eigenvalue_bounds C y y'' v (τ.trans τ₂) →
      ∃ v', is_admissible_triple_idempotent_eigenvalue_bounds C y' y'' v' τ₂ ∧ v = v' * u := fun h ⟨_, _, m, l⟩ =>
    let ⟨v', s, t⟩ := h.split G'.preserves_mem m; ⟨v', s, injective_idempotent_eigenvalue_bounds h3 l t⟩
  refine ⟨fun x => (G'.co _).trans (congrArg τ₂ (G.co x)), fun a => (G'.nu _).trans (G.nu a), (congrArg τ₂ G.main_bounded_result).trans G'.main_bounded_result,
    fun y y' w m => ?_, fun c m c' m' d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk o o₁ h h₁ q o' h_height_bound_17 f => ?_,
    fun M m c y y' z z' u v h h' q s => ?_⟩
  · obtain ⟨_, u, h⟩ := G.ex (C.wf _ _ _ _ m).1
    obtain ⟨v, s, t⟩ := h.split G'.preserves_mem m
    exact ⟨_, modular_set_mul_closed s.1 h.1, t⟩
  · obtain ⟨z, a, r⟩ := G.ex h.X.1
    obtain ⟨z₁, a₁, r₁⟩ := G.ex h₁.X.1
    obtain ⟨δ, hk', rfl, q'⟩ := admissible_beta_existence h3 fn hk r r₁
    obtain ⟨F, s⟩ := G.on m o r
    obtain ⟨F₁, s₁⟩ := G.on m' o₁ r₁
    obtain ⟨b, t, rfl⟩ := sp r h
    obtain ⟨b₁, t₁, rfl⟩ := sp r₁ h₁
    exact G'.sg c m c' m' d δ β _ _ z y' b b₁ F F₁ E' E₁' _ hk' s s₁ t t₁ (cancel_mul_left h3 r.1.1 (by
      rw [mul_assoc, q, mul_assoc, mul_assoc, q'])) o' h_height_bound_17 (G.sg c m c' m' d α δ x x₁ y z a a₁ E E₁ F F₁ k hk o o₁ r r₁ q' s s₁ f)
  obtain ⟨z₁, b, r'⟩ := G.ex h'.X.1
  obtain ⟨y₁, a, r, j⟩ := G.linear_combination_of_evaluations h3 m c r' h.X.1
  obtain ⟨u, t, rfl⟩ := sp r h
  obtain ⟨v, t', rfl⟩ := sp r' h'
  refine G'.sp M m c _ _ _ _ u v t t' ?_ (G.sp M m c _ _ _ _ a b r r' j s)
  simpa only [mul_assoc, right_inverse_in_units_set h3 r'.1.1, mul_one] using
    rel_mul_right (integral_iff_unit_everywhere.1 r'.1.2.2) (relation_M_transitive (relation_M_symmetric (rel_mul_left (fun _ => modular_set_implies_condition t.1) j)) q)
theorem sigma_iterate_existence (preserves_mem : ∀ y y' w, C.is_Galois_equivariant_pair e.v.σ y y' w → ∃ u ∈ unit_approximation_set D p 3, structure_good_function w u) :
    (∃ τ', hypothesis_structure_nonzero_weights e e.v.σ τ') ∧ ∀ f : ℕ, ∃ τ', hypothesis_structure_nonzero_weights e (e.v.σ ^ f) τ' := by
  have nu := fun a => (e.v.fr a).1
  have G : hypothesis_structure_nonzero_weights e e.v.σ ((e.v.σ.toRingHom.comp e.w.V.subtype).codRestrict e.w.V fun a =>
      (e.valuation_power_set_bound _).2 ((nu _).trans_le ((e.valuation_power_set_bound _).1 a.2))) :=
    galois_data_construction h3 fn (.inl fun x m => e.toLoc.lower_tail_sup.2 ((e.v.fr x).2 ((e.valuation_power_set_bound x).1 m))) (fun _ => rfl) nu preserves_mem
  refine ⟨⟨_, G⟩, fun f => ?_⟩
  induction f with
  | zero =>
    rw [pow_zero]
    refine ⟨.id _, galois_data_construction (τ := .refl ℂ) h3 fn (.inr fun x _ => by simp) (fun _ => rfl) (fun _ => rfl) fun y y' w m => ?_⟩
    obtain ⟨γ, g, -, t⟩ := (C.one y (C.wf _ _ _ _ m).1 y' w).1 m
    exact ⟨_, unit_in_level_set h3 (gamma_construction_in_special_set g), fun M m _ => congruent_implies_prime_congruence (t M m)⟩
  | succ f ih =>
    rw [pow_succ']
    exact ih.elim fun _ G' => ⟨_, G'.comp h3 fn G⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
