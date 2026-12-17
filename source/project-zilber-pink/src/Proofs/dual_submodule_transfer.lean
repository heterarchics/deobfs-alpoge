import Proofs.admissible_ring_torsion

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence
open Matrix Module almost_complex_lattice_automorphic.L
variable {n m : ℕ} {U U' V : nat_le_mul_class n}

def sum_x_coords (U : nat_le_mul_class n) : Submodule local_data_structure_p_adic_valuation_galois_2 (vec_2 n local_data_structure_p_adic_valuation_galois_2) where
  carrier := {y | ∀ φ : local_data_structure_p_adic_valuation_galois_2 →ₗ[ℚ] ℚ, φ ∘ y ∈ U}
  zero_mem' φ := (congrArg (· ∈ U) (funext fun _ => φ.map_zero)).mpr U.zero_mem
  add_mem' a b φ := (congrArg (· ∈ U) (funext fun _ => φ.map_add _ _)).mpr (U.add_mem (a φ) (b φ))
  smul_mem' c _ h φ := h (φ ∘ₗ LinearMap.mulLeft ℚ c)
theorem exists_weight_one : ∃ φ : local_data_structure_p_adic_valuation_galois_2 →ₗ[ℚ] ℚ, ∀ q, φ (algebraMap ℚ local_data_structure_p_adic_valuation_galois_2 q) = q :=
  ((Algebra.linearMap ℚ local_data_structure_p_adic_valuation_galois_2).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ local_data_structure_p_adic_valuation_galois_2).injective)).imp
    fun _ h q => LinearMap.congr_fun h q
theorem linear_map_rational_scalar (φ : local_data_structure_p_adic_valuation_galois_2 →ₗ[ℚ] ℚ) (x : vec_2 n ℚ) : φ ∘ semiconj_map x = φ 1 • x := funext fun i => by
  show φ (algebraMap ℚ local_data_structure_p_adic_valuation_galois_2 (x i)) = φ 1 * x i
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
theorem linear_map_commutes_with_matrix (φ : local_data_structure_p_adic_valuation_galois_2 →ₗ[ℚ] ℚ) (α : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ) (y : vec_2 n local_data_structure_p_adic_valuation_galois_2) : φ ∘ (mod_p_map α *ᵥ y) = α *ᵥ (φ ∘ y) := funext fun i => by
  show φ (∑ j, algebraMap ℚ local_data_structure_p_adic_valuation_galois_2 (α i j) * y j) = ∑ j, α i j * φ (y j)
  simp only [map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem inst_mem_setOf {y z : vec_2 n local_data_structure_p_adic_valuation_galois_2} (h : ∀ φ : local_data_structure_p_adic_valuation_galois_2 →ₗ[ℚ] ℚ, φ ∘ y = φ ∘ z) : y = z := funext fun i =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by rw [map_sub, sub_eq_zero]; exact congrFun (h φ) i)
theorem dual_submodule_rational_iff {x : vec_2 n ℚ} : semiconj_map x ∈ sum_x_coords U ↔ x ∈ U :=
  ⟨fun h => let ⟨φ, e⟩ := exists_weight_one; (congrArg (· ∈ U) (funext fun i => e (x i))).mp (h φ), fun h φ => linear_map_rational_scalar φ x ▸ U.smul_mem _ h⟩
theorem dual_submodule_monotone_transfer_structure_congruence (h : U ≤ V) : sum_x_coords U ≤ sum_x_coords V := fun _ a φ => h (a φ)
theorem dual_submodule_top_universal (y : vec_2 n local_data_structure_p_adic_valuation_galois_2) : y ∈ sum_x_coords ⊤ := fun _ => trivial
theorem dual_submodule_bot_trivial {y : vec_2 n local_data_structure_p_adic_valuation_galois_2} (h : y ∈ sum_x_coords ⊥) : y = 0 := inst_mem_setOf fun φ => (h φ).trans (funext fun _ => φ.map_zero.symm)
theorem dual_submodule_inter {y : vec_2 n local_data_structure_p_adic_valuation_galois_2} (a : y ∈ sum_x_coords U) (b : y ∈ sum_x_coords V) : y ∈ sum_x_coords (U ⊓ V) := fun φ => ⟨a φ, b φ⟩
theorem scalar_mul_maps_span {α : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ} {W : nat_le_mul_class m} (h : ∀ x ∈ U, α *ᵥ x ∈ W) {y : vec_2 n local_data_structure_p_adic_valuation_galois_2} (a : y ∈ sum_x_coords U) : mod_p_map α *ᵥ y ∈ sum_x_coords W :=
  fun φ => linear_map_commutes_with_matrix φ α y ▸ h _ (a φ)
theorem scalar_mul_comp_linear_eq_zero {α : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ} {y : vec_2 n local_data_structure_p_adic_valuation_galois_2} (h : mod_p_map α *ᵥ y = 0) (φ : local_data_structure_p_adic_valuation_galois_2 →ₗ[ℚ] ℚ) : α *ᵥ (φ ∘ y) = 0 := by
  rw [← linear_map_commutes_with_matrix, h]; exact funext fun _ => φ.map_zero
theorem proj (U : nat_le_mul_class n) : ∃ P : sq_matrix n ℚ, (∀ x, P *ᵥ x ∈ U) ∧ ∀ x ∈ U, P *ᵥ x = x := by
  obtain ⟨f, h⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.toMatrix' (U.subtype ∘ₗ f), fun x => ?_, fun x a => ?_⟩ <;> rw [← toLin'_apply, toLin'_toMatrix']
  exacts [(f x).2, congrArg Subtype.val (LinearMap.congr_fun h ⟨x, a⟩)]
theorem span_le_of_gen_le {W : Submodule local_data_structure_p_adic_valuation_galois_2 (vec_2 n local_data_structure_p_adic_valuation_galois_2)} (h : ∀ x ∈ U, semiconj_map x ∈ W) : sum_x_coords U ≤ W := fun y a => by
  obtain ⟨P, p, q⟩ := proj U
  have e : mod_p_map P *ᵥ y = y := inst_mem_setOf fun φ => (linear_map_commutes_with_matrix φ P y).trans (q _ (a φ))
  rw [← e, pi_eq_sum_univ' y, mulVec_sum]
  refine sum_mem fun j _ => ?_
  rw [mulVec_smul, ← embedding_single, rat_matrix_mul_vec_embedding]
  exact W.smul_mem _ (h _ (p _))
theorem nat_scalar_mem_iff_mem {M : Type} [AddCommGroup M] [Module ℚ M] {W : Submodule ℚ M} {d : ℕ} (p : 0 < d) {x : M} :
    (d : ℚ) • x ∈ W ↔ x ∈ W := W.smul_mem_iff (Nat.cast_ne_zero.2 p.ne')
theorem le_of_gen_le {W : nat_le_mul_class n} (h : ∀ a, cast_vec_int_to_rat a ∈ U → cast_vec_int_to_rat a ∈ W) : U ≤ W := fun x a => by
  obtain ⟨d, A, _, p, e, -⟩ := exists_common_denominator_for_two_vectors x x
  exact (nat_scalar_mem_iff_mem p).1 (e ▸ h A (e ▸ U.smul_mem _ a))
theorem matrix_mul_span_mem {g : algebraic_structure_data_centralizer_adjoin_approximation m n local_data_structure_p_adic_valuation_galois_2} {W : Submodule local_data_structure_p_adic_valuation_galois_2 (vec_2 m local_data_structure_p_adic_valuation_galois_2)} (h : ∀ x ∈ U, g *ᵥ semiconj_map x ∈ W) : ∀ y ∈ sum_x_coords U, g *ᵥ y ∈ W :=
  span_le_of_gen_le (W := W.comap g.mulVecLin) h
theorem mul_le' {g : algebraic_structure_data_centralizer_adjoin_approximation m n local_data_structure_p_adic_valuation_galois_2} {W : Submodule local_data_structure_p_adic_valuation_galois_2 (vec_2 m local_data_structure_p_adic_valuation_galois_2)} (h : ∀ a, cast_vec_int_to_rat a ∈ U → g *ᵥ semiconj_map (cast_vec_int_to_rat a) ∈ W) :
    ∀ y ∈ sum_x_coords U, g *ᵥ y ∈ W := matrix_mul_span_mem (le_of_gen_le (W := ((W.comap g.mulVecLin).restrictScalars ℚ).comap semiconj_map) h)
theorem exists_int_annihilator_and_dense (U : nat_le_mul_class n) : ∃ (d : ℕ) (Q : sq_matrix n ℤ), 0 < d ∧ (∀ x ∈ U, map_int_to_rat Q *ᵥ x = 0) ∧ ∀ x, (d : ℚ) • x - map_int_to_rat Q *ᵥ x ∈ U := by
  obtain ⟨P, p, q⟩ := proj U
  obtain ⟨d, Q, _, a, e, -⟩ := exists_common_denominator_for_two_matrices (1 - P) 1
  refine ⟨d, Q, a, fun x b => ?_, fun x => ?_⟩ <;> rw [e, smul_mulVec, sub_mulVec, one_mulVec]
  · rw [q x b, sub_self, smul_zero]
  · rw [← smul_sub, sub_sub_cancel]; exact U.smul_mem _ (p x)
theorem limit_of_gen_in_span {b : ℕ → vec_2 n ℤ} (h : ∀ N, cast_vec_int_to_rat (b N) ∈ U) : boolean_component_weight b ∈ sum_x_coords U := fun φ => by
  obtain ⟨d, Q, p, q, r⟩ := exists_int_annihilator_and_dense U
  have e : (fun N => Q *ᵥ b N) = fun _ => 0 := funext fun N => embedding_injective_transfer_structure_congruence (by rw [embedding_mul_vec, q _ (h N), embedding_zero_transfer_structure_congruence])
  have := r (φ ∘ boolean_component_weight b)
  rwa [scalar_mul_comp_linear_eq_zero (by rw [← of_real_implies_complex, ← limit_of_pointwise_mul_eq_mul_limit, e, limit_of_constant_seq, embedding_zero_transfer_structure_congruence, map_zero]), sub_zero, nat_scalar_mem_iff_mem p] at this

variable {u u' : ℕ → sq_matrix n ℤ} {v : ℕ → sq_matrix m ℤ}
theorem equiv_iff_span_map (c : approx_sequence u) : perm_agreeing_below u U U' ↔ ∀ y ∈ sum_x_coords U, ad_mul_vec_swap_right u *ᵥ y ∈ sum_x_coords U' := by
  refine ⟨fun h => mul_le' fun a b => ?_, fun h N p a b => ?_⟩
  · have : ∀ N : ℕ, ∃ z, cast_vec_int_to_rat z ∈ U' ∧ (0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - z) i) := fun N => by
      by_cases p : 0 < N
      exacts [(h N p a b).imp fun _ e => ⟨e.1, fun _ => e.2⟩, ⟨0, by rw [embedding_zero_transfer_structure_congruence]; exact U'.zero_mem, fun e => absurd e p⟩]
    choose z e e' using this
    rw [← limit_of_constant_seq, ← limit_of_pointwise_mul_eq_mul_limit, limit_congr_mod e']
    exact limit_of_gen_in_span e
  · obtain ⟨d, Q, p', q, r⟩ := exists_int_annihilator_and_dense U'
    have t := Nat.mul_pos p' p
    have := (limit_mul_vec_eq_zero_iff ((approx_sequence.const Q).mul c) (a := a)).2 (by
      rw [approx_to_adic_matrix_mul, of_real_implies_complex, ← mulVec_mulVec]; exact dual_submodule_bot_trivial (scalar_mul_maps_span q (h _ (dual_submodule_rational_iff.2 b)))) _ t
    choose z e using this
    refine ⟨u (d * N) *ᵥ a - (N : ℤ) • z, (nat_scalar_mem_iff_mem p').1 ((congrArg (· ∈ U') (funext fun i => ?_)).mp (r (cast_vec_int_to_rat (u (d * N) *ᵥ a)))),
      fun i => ?_⟩
    · rw [← embedding_mul_vec, mulVec_mulVec]
      simp only [cast_vec_int_to_rat, Pi.sub_apply, Pi.smul_apply, e, smul_eq_mul]
      push_cast; ring
    · rw [← sub_add]
      exact dvd_add (approx_cong_vec_mul (c N _ t (Dvd.intro_left _ rfl)) a i) (Dvd.intro _ rfl)
theorem equiv_of_gen_map (c : approx_sequence u) (h : ∀ x ∈ U, ad_mul_vec_swap_right u *ᵥ semiconj_map x ∈ sum_x_coords U') : perm_agreeing_below u U U' := (equiv_iff_span_map c).2 (matrix_mul_span_mem h)
theorem equiv_iff_gen_eq (c : approx_sequence u) {a a' : vec_2 n ℚ} : germ_data_structure u a a' ↔ ad_mul_vec_swap_right u *ᵥ semiconj_map a = semiconj_map a' :=
  ⟨fun ⟨d, A, A', p, e, e', h⟩ => by rwa [limit_mul_eq_iff c, e, e', map_smul, map_smul, mulVec_smul, lift_factorization_existence p] at h, fun h => by
    obtain ⟨d, A, A', p, e, e'⟩ := exists_common_denominator_for_two_vectors a a'
    exact ⟨d, A, A', p, e, e', by rwa [limit_mul_eq_iff c, e, e', map_smul, map_smul, mulVec_smul, lift_factorization_existence p]⟩⟩
theorem equiv_int_iff_matrix_eq (c : approx_sequence u) (c' : approx_sequence v) {A B : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ} :
    (∀ N, 0 < N → congruent_mod_n N (v N * A) (B * u N)) ↔ ad_mul_vec_swap_right v * mod_p_map (map_int_to_rat A) = mod_p_map (map_int_to_rat B) * ad_mul_vec_swap_right u :=
  (zmod_matrix_equiv_iff (c'.mul (.const A)) ((approx_sequence.const B).mul c)).trans (by rw [approx_to_adic_matrix_mul, approx_to_adic_matrix_mul, of_real_implies_complex, of_real_implies_complex])
theorem equiv_iff_rational_matrix_eq (c : approx_sequence u) (c' : approx_sequence v) {α β : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ} : canonical_submodule_pair u v α β ↔ ad_mul_vec_swap_right v * mod_p_map α = mod_p_map β * ad_mul_vec_swap_right u :=
  ⟨fun ⟨d, A, B, p, e, e', h⟩ => by
    rwa [equiv_int_iff_matrix_eq c c', map_int_to_rat, map_int_to_rat, e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, lift_factorization_existence p] at h, fun h => by
    obtain ⟨d, A, B, p, e, e'⟩ := exists_common_denominator_for_two_matrices α β
    exact ⟨d, A, B, p, e, e', by rwa [equiv_int_iff_matrix_eq c c', e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, lift_factorization_existence p]⟩⟩
theorem equiv_on_submodule_iff (c : approx_sequence u) (c' : approx_sequence v) {α β : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ} :
    matrix_congruence_compatibility u v U α β ↔ ∀ y ∈ sum_x_coords U, ad_mul_vec_swap_right v *ᵥ mod_p_map α *ᵥ y = mod_p_map β *ᵥ ad_mul_vec_swap_right u *ᵥ y := by
  have k : ∀ (d : ℕ) (A B : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ), 0 < d → map_int_to_rat A = (d : ℚ) • α → map_int_to_rat B = (d : ℚ) • β → ∀ y,
      ad_mul_vec_swap_right (fun N => v N * A - B * u N) *ᵥ y = 0 ↔ ad_mul_vec_swap_right v *ᵥ mod_p_map α *ᵥ y = mod_p_map β *ᵥ ad_mul_vec_swap_right u *ᵥ y := fun d A B p e e' y => by
    rw [approx_to_adic_matrix_sub, approx_to_adic_matrix_mul, approx_to_adic_matrix_mul, of_real_implies_complex, of_real_implies_complex, e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, sub_mulVec,
      sub_eq_zero, smul_mulVec, smul_mulVec, lift_factorization_existence p, mulVec_mulVec, mulVec_mulVec]
  have w := fun A B : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ => (c'.mul (.const A)).sub_2 ((approx_sequence.const B).mul c)
  refine ⟨fun ⟨d, A, B, p, e, e', h⟩ y a => (k d A B p e e' y).1
    (mul_le' (W := ⊥) (fun z b => (limit_mul_vec_eq_zero_iff (w A B)).1 fun N q => h N q z b) y a), fun h => ?_⟩
  obtain ⟨d, A, B, p, e, e'⟩ := exists_common_denominator_for_two_matrices α β
  exact ⟨d, A, B, p, e, e', fun N q z b => (limit_mul_vec_eq_zero_iff (w A B)).2 ((k d A B p e e' _).2 (h _ (dual_submodule_rational_iff.2 b))) N q⟩

theorem unit_smul_submodule_mem_iff {w w' : sq_matrix n local_data_structure_p_adic_valuation_galois_2} (e : w * w' = 1) {W : Submodule local_data_structure_p_adic_valuation_galois_2 (vec_2 n local_data_structure_p_adic_valuation_galois_2)} (h : ∀ y ∈ W, w *ᵥ y ∈ W) {y : vec_2 n local_data_structure_p_adic_valuation_galois_2}
    (a : w *ᵥ y ∈ W) : y ∈ W := by
  have := OrzechProperty.injective_of_surjective_endomorphism (W.mapQ W w.mulVecLin h) fun z => by
    obtain ⟨z, rfl⟩ := W.mkQ_surjective z
    exact ⟨W.mkQ (w' *ᵥ z), congrArg W.mkQ (show w *ᵥ w' *ᵥ z = z by rw [mulVec_mulVec, e, one_mulVec])⟩
  exact (Submodule.Quotient.mk_eq_zero W).1 (this (((Submodule.Quotient.mk_eq_zero W).2 a).trans (map_zero _).symm))
theorem conjugate_sandwich_eq_id {g g' : sq_matrix n local_data_structure_p_adic_valuation_galois_2} (e : g * g' = 1) (h : ∀ y ∈ sum_x_coords U, g *ᵥ y ∈ sum_x_coords U') (r : finrank ℚ U' ≤ finrank ℚ U) :
    (∀ y ∈ sum_x_coords U', g' *ᵥ y ∈ sum_x_coords U) ∧ finrank ℚ U ≤ finrank ℚ U' := by
  obtain ⟨f, i⟩ := finrank_le_iff_exists_linearMap.1 r
  obtain ⟨T, t⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofInjective (U.subtype ∘ₗ f) (U.injective_subtype.comp i))
  have a : ∀ (S : vec_2 n ℚ →ₗ[ℚ] vec_2 n ℚ) x, LinearMap.toMatrix' S *ᵥ x = S x := fun S x => by rw [← toLin'_apply, toLin'_toMatrix']
  have b : ∀ x ∈ U', LinearMap.toMatrix' T.toLinearMap *ᵥ x ∈ U := fun x c => by
    rw [a]; exact (congrArg (· ∈ U) (t ⟨x, c⟩)).mp (f ⟨x, c⟩).2
  have k : ∀ y, mod_p_map (LinearMap.toMatrix' T.toLinearMap) *ᵥ y ∈ sum_x_coords U → g' *ᵥ y ∈ sum_x_coords U := fun y c =>
    unit_smul_submodule_mem_iff (w := mod_p_map (LinearMap.toMatrix' T.toLinearMap) * g) (w' := g' * mod_p_map (LinearMap.toMatrix' T.symm.toLinearMap))
      (by rw [mul_assoc, ← mul_assoc g, e, one_mul, ← rat_matrix_det_mul, ← LinearMap.toMatrix'_comp, T.comp_symm, LinearMap.toMatrix'_id, rat_matrix_det_one])
      (fun z d => by rw [← mulVec_mulVec]; exact scalar_mul_maps_span b (h z d)) (by rwa [mulVec_mulVec, mul_assoc, e, mul_one])
  refine ⟨fun y c => k y (scalar_mul_maps_span b c), (T.symm.finrank_map_eq U).symm.trans_le (Submodule.finrank_mono ?_)⟩
  rintro _ ⟨x, c, rfl⟩
  have := h _ (k (semiconj_map (T.symm x)) (by rw [rat_matrix_mul_vec_embedding, a, dual_submodule_rational_iff]; simpa using c))
  rwa [mulVec_mulVec, e, one_mulVec, dual_submodule_rational_iff] at this
theorem unit_submodule_dim_le {g g' : sq_matrix n local_data_structure_p_adic_valuation_galois_2} (e : g * g' = 1) (h : ∀ y ∈ sum_x_coords U, g *ᵥ y ∈ sum_x_coords U') : finrank ℚ U ≤ finrank ℚ U' :=
  (le_total _ _).elim id fun r => (conjugate_sandwich_eq_id e h r).2

theorem map_matrix_adjoint_commutes {R S : Type} [CommRing R] [CommRing S] (L : structure_alt_jac n) (φ : R →+* S) (x : vec_2 n R) :
    (ad L R x).map φ = ad L S (φ ∘ x) := by ext i j; simp [ad, Matrix.sum_apply]
theorem ad_coe_int_to_rat (L : structure_alt_jac n) (x : vec_2 n ℚ) : ad L local_data_structure_p_adic_valuation_galois_2 (semiconj_map x) = mod_p_map (ad L ℚ x) := (map_matrix_adjoint_commutes L (algebraMap ℚ local_data_structure_p_adic_valuation_galois_2) x).symm
theorem ad_int_seq_to_int (L : structure_alt_jac n) (x : ℕ → vec_2 n ℤ) : ad_mul_vec_swap_right (fun N => ad L ℤ (x N)) = ad L local_data_structure_p_adic_valuation_galois_2 (boolean_component_weight x) := by
  rw [boolean_component_weight, ← map_matrix_adjoint_commutes, ad_mul_vec_swap_right]; congr 1; ext i j N
  simp only [ad, of_apply, Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, smul_eq_mul]; rfl
theorem char_poly_int_to_rat (L : structure_alt_jac n) : transpose_relation L local_data_structure_p_adic_valuation_galois_2 = mod_p_map (transpose_relation L ℚ) := Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ local_data_structure_p_adic_valuation_galois_2) _).symm
theorem of_commute_condition {L : structure_alt_jac n} {L' : structure_alt_jac m} {g : algebraic_structure_data_centralizer_adjoin_approximation m n local_data_structure_p_adic_valuation_galois_2}
    (h : ∀ a, g * ad L local_data_structure_p_adic_valuation_galois_2 (semiconj_map (cast_vec_int_to_rat a)) = ad L' local_data_structure_p_adic_valuation_galois_2 (g *ᵥ semiconj_map (cast_vec_int_to_rat a)) * g) (x : vec_2 n local_data_structure_p_adic_valuation_galois_2) : g * ad L local_data_structure_p_adic_valuation_galois_2 x = ad L' local_data_structure_p_adic_valuation_galois_2 (g *ᵥ x) * g := by
  have e := fun i => h (Pi.single i 1)
  simp only [embedding_single, ad_eq_linear_map] at e
  rw [ad_eq_linear_map, ad_eq_linear_map, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
namespace unit_congruence_pair
variable {D : data_bundle_almost_complex_lattice_automorphic} {u u' : ℕ → sq_matrix D.n ℤ} (w : unit_congruence_pair D u u')
include w
theorem symm : unit_congruence_pair D u' u := ⟨fun N N' p d => (w.galois_equivariant_pair_implies_approx_sequence N N' p d).symm, fun N p a => (w.commutator_x N p a).symm, fun N p => (w.inv N p).symm⟩
theorem c : approx_sequence u := fun N N' p d => (w.galois_equivariant_pair_implies_approx_sequence N N' p d).1
theorem i : ad_mul_vec_swap_right u * ad_mul_vec_swap_right u' = 1 := by rw [← approx_to_adic_matrix_mul, ← one_in_subgroup]; exact adjoint_map_commutes fun N p => (w.inv N p).2
theorem inv_apply_2 (y : vec_2 D.n local_data_structure_p_adic_valuation_galois_2) : ad_mul_vec_swap_right u *ᵥ ad_mul_vec_swap_right u' *ᵥ y = y := by rw [mulVec_mulVec, w.i, one_mulVec]
theorem h : parabolic_automorphism_structure D.L (ad_mul_vec_swap_right u) := of_commute_condition fun a => by
  rw [← limit_of_constant_seq, ← limit_of_pointwise_mul_eq_mul_limit, ← ad_int_seq_to_int, ← ad_int_seq_to_int, ← approx_to_adic_matrix_mul, ← approx_to_adic_matrix_mul]; exact adjoint_map_commutes fun N p => (w.commutator_x N p a).1
theorem k (y z : vec_2 D.n local_data_structure_p_adic_valuation_galois_2) : fixed_subfield_def D (ad_mul_vec_swap_right u *ᵥ y) (ad_mul_vec_swap_right u *ᵥ z) = fixed_subfield_def D y z := by
  rw [fixed_subfield_def, fixed_subfield_def, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, w.h.transpose_relation w.i]
end unit_congruence_pair

end almost_complex_lattice_automorphic.transfer_structure_congruence
