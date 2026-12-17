import Proofs.frame_pade_approximation
import Proofs.p_adic_relation_props
import Proofs.ring_hom_valuation_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.general_block_matrix
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A data_bundle_almost_complex_lattice_automorphic MvPolynomial
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound renaming_disjoint_prop structure_main_conditions local_data_structure_local_embedding_approximation_2)

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L M N d k : ℕ} {a a' : partition_data e L}
  {P B K : Type} [CommRing P] [CommRing B] {𝓗 : Set (sq_matrix D.n ℚ)} {ι : a.R →+* B} {ι' : a'.R →+* B} {ω : B} {ζ : e.w.V} {c : sq_matrix e.s.N B}
  {α : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} {E E' : symplectic_change_of_basis e} {κ : sq_matrix D.n (contraction_like_map p)}
theorem zeta_eval_pair {K : Type} [Field K] [CharZero K] (k : ℕ) : (p : K) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero)
theorem height_module_rank_nonneg (h : M.Coprime p) : 0 < 3 * M := Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun z => (hasDerivAt_product_scaled (p := p)).ne_one (by simpa [z] using h))
theorem is_unit_mod_p_adic {ξ} {Γ : sq_matrix e.s.N ℂ} (o : a'.is_pull_family ξ y E') (h : multiplier_structure D D d α) (u : (p : ℂ) ^ k • (E' * le_pow_base_bound α) = Γ * E) : IsUnit Γ.det := by
  refine (isUnit_iff_isUnit_det _).1 (vecMul_injective_iff_isUnit.1 fun v w r => ?_)
  by_cases n : Nonempty (Fin e.s.N)
  · have t : ∀ v : vec_2 e.s.N ℂ, (of (fun _ => (p : ℂ) ^ k • v) : sq_matrix e.s.N ℂ) * E' = of (fun _ => v ᵥ* Γ) * E * le_pow_base_bound α⁻¹ := fun v => by
      show ((p : ℂ) ^ k • (of (fun _ => v) : sq_matrix e.s.N ℂ)) * E' = _
      rw [show (of fun _ => v ᵥ* Γ : sq_matrix e.s.N ℂ) = of (fun _ => v) * Γ from rfl, Matrix.mul_assoc _ Γ, ← u, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation h, Matrix.mul_one]
    have := t v
    rw [show v ᵥ* Γ = w ᵥ* Γ from r, ← t w] at this
    exact smul_right_injective _ (zeta_eval_pair (K := ℂ) (p := p) k) (congrFun (matrix_congruence_left_cancellation o this) n.some)
  · exact funext fun i => (n ⟨i⟩).elim
variable (𝓗 k) in
def morphism_data_spectral_diophantine_framework (j : e.W →+* P) (u : a.R → P) (u' : a'.R → P) (G Γ : sq_matrix e.s.N P) (χ : P →+* e.w.V) : Prop := χ.comp j = e.ι ∧
  ∃ α ∈ 𝓗, ∃ (x : a.R →+* e.w.V) (x' : a'.R →+* e.w.V), ∃ y E E' c', ⇑x = χ ∘ u ∧ ⇑x' = χ ∘ u' ∧ a.is_pull_family x y E ∧ a'.is_pull_family x' (transpose_2 α y) E' ∧ (p : ℂ) ^ k • (E' * le_pow_base_bound α) = c' * E ∧
    c' * (G.map χ).map e.w.V.subtype = (Γ.map χ).map e.w.V.subtype
section
variable {j : e.W →+* P} {u : a.R → P} {u' : a'.R → P} {G Γ : sq_matrix e.s.N P} (T : structure_main_conditions a a' 𝓗 B ι ι' ω ζ k c)
include T
theorem existence_of_extension_valuation_transfer_conjugation [Field K] [IsAlgClosed K] (χ : P →+* K) (h : ∀ f, (∀ ev, morphism_data_spectral_diophantine_framework k 𝓗 j u u' G Γ ev → ev f = 0) → χ f = 0) :
    ∃ w, ∃ z : B →+* K, e.ι w = ζ ∧ z ω = χ (j w) ∧ (∀ r, z (ι r) = χ (u r)) ∧ (∀ r, z (ι' r) = χ (u' r)) ∧ c.map z * G.map χ = Γ.map χ := by
  obtain ⟨fin, q, int_to_rat_coe, -, hq⟩ := T.fin
  let w : e.W := ⟨⟨ζ.1, (e.hK.2 _).2 fun ε l => ⟨_, Subfield.subset_closure ⟨q, int_to_rat_coe, congrArg Subtype.val hq⟩, by simpa using l⟩⟩, ζ.2⟩
  have : ∀ t : {ev // morphism_data_spectral_diophantine_framework k 𝓗 j u u' G Γ ev}, ∃ z : B →+* e.w.V, z ω = t.1 (j w) ∧ (∀ r, z (ι r) = t.1 (u r)) ∧
      (∀ r, z (ι' r) = t.1 (u' r)) ∧ c.map z * G.map t.1 = Γ.map t.1 := by
    rintro ⟨t, h0, α, m, x, x', y, E, E', c', h1, h2, o, o', h3, h4⟩
    obtain ⟨z, z0, rfl, rfl, rfl⟩ := (T.special_mu_set x x' c').2 ⟨α, m, y, E, E', o, o', h3⟩
    exact ⟨z, z0.trans (RingHom.congr_fun h0 w).symm, congrFun h1, congrFun h2,
      Matrix.map_injective e.w.V.subtype_injective ((Matrix.map_mul (f := e.w.V.subtype)).trans h4)⟩
  choose z h0 h1 h2 h3 using this
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := lo fin Subtype.val z χ (fun f k => h f fun t m => k ⟨t, m⟩) (sup_le
    (fun _ ⟨r, k⟩ => ⟨u r, k ▸ funext fun t => (h1 t r).symm⟩) fun _ ⟨r, k⟩ => ⟨u' r, k ▸ funext fun t => (h2 t r).symm⟩)
  have o : ∀ b f, (∀ t, z t b = t.1 f) → Z b = χ f := fun b f k => by simpa using one_point_weighted_sum_probabilistic_independence_bounds Unit (fun _ => b) 1 f (by simpa using k)
  exact ⟨w, Z, rfl, o _ _ h0, fun r => o _ _ (h1 · r), fun r => o _ _ (h2 · r),
    Matrix.ext fun i l => one_point_weighted_sum_probabilistic_independence_bounds _ (c i) (G · l) (Γ i l) fun t => congrFun₂ (h3 t) i l⟩
theorem evaluation_condition_sufficient (χ : P →+* e.w.V) (hj : χ.comp j = e.ι) (h : ∀ f, (∀ ev, morphism_data_spectral_diophantine_framework k 𝓗 j u u' G Γ ev → ev f = 0) → χ f = 0) :
    morphism_data_spectral_diophantine_framework k 𝓗 j u u' G Γ χ := by
  obtain ⟨w, z, rfl, h0, h1, h2, h3⟩ := existence_of_extension_valuation_transfer_conjugation T (e.w.V.subtype.comp χ) fun f k => congrArg Subtype.val (h f k)
  have l : ι.range ⊔ ι'.range ≤ e.w.V.toSubring.comap z := sup_le (fun _ ⟨r, k⟩ => k ▸ show z (ι r) ∈ e.w.V from h1 r ▸ (χ _).2)
    fun _ ⟨r, k⟩ => k ▸ show z (ι' r) ∈ e.w.V from h2 r ▸ (χ _).2
  have i : ∀ b, z b ∈ e.w.V := fun b => integral_in_valuation_subring _ (cauchy_seq_rat_is_int T.fin.1 z _ (fun _ h => l h) b)
  obtain ⟨α, m, y, E, E', o, o', k⟩ := (T.special_mu_set _ _ _).1 ⟨z.codRestrict _ i,
    Subtype.ext (h0.trans (congrArg Subtype.val (RingHom.congr_fun hj w))), rfl, rfl, rfl⟩
  exact ⟨hj, α, m, _, _, y, E, E', _, funext fun r => Subtype.ext (h1 r), funext fun r => Subtype.ext (h2 r), o, o', k, h3⟩
end
def eval_two_hom_construction (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : sq_matrix e.s.N P) : filtration_structure_module_map_teichmuller_2.projection_pair_data e a a' →+* P :=
  eval₂Hom j (Sum.elim x (Sum.elim x' fun i => Γ i.1 i.2))
variable (a a') in
def generic_matrix_valuation_transfer_conjugation : sq_matrix e.s.N (filtration_structure_module_map_teichmuller_2.projection_pair_data e a a') := of fun i l => .X (.inr (.inr (i, l)))
section
variable (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : sq_matrix e.s.N P)
theorem eval_hom_composes_to_j : (eval_two_hom_construction j x x' Γ).comp C = j := RingHom.ext fun _ => eval₂Hom_C _ _ _
theorem eval_hom_on_left_injection (r) : eval_two_hom_construction j x x' Γ (.X (.inl r)) = x r := eval₂Hom_X' _ _ _
theorem eval_x_inr_inl_eq_xprime (r) : eval_two_hom_construction j x x' Γ (.X (.inr (.inl r))) = x' r := eval₂Hom_X' _ _ _
theorem map_eval_eq_gamma : (generic_matrix_valuation_transfer_conjugation a a').map (eval_two_hom_construction j x x' Γ) = Γ := Matrix.ext fun _ _ => eval₂Hom_X' _ _ _
end
theorem base_case_zero_index {n m : Type} (f : P →+* B) (g : Matrix n m P) : ((p : P) ^ k • g).map f = (p : B) ^ k • g.map f := Matrix.ext fun _ _ => by simp
theorem identity_map_ofReal {n : ℕ} (f : P →+* B) : (1 : sq_matrix n P).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem exists_factor_gamma {Γ : sq_matrix e.s.N ℂ} (u : (p : ℂ) ^ N • E' = Γ * E) : ∃ c', (p : ℂ) ^ k • E' = c' * E ∧ (p : ℂ) ^ N • c' = (p : ℂ) ^ k • Γ :=
  ⟨((p : ℂ) ^ k / p ^ N) • Γ, by rw [Matrix.smul_mul, ← u, smul_smul, div_mul_cancel₀ _ (zeta_eval_pair N)], by
    rw [smul_smul, mul_div_cancel₀ _ (zeta_eval_pair N)]⟩
theorem zmod_char_group_homomorphism {α₀ o} (l : 0 < L) (h : p_adic_approximation_p_adic_valuation_galois_2 L (semiconj_map p α₀) κ) : α ∈ local_data_structure_local_embedding_approximation_2 e.w D L N o α₀ ↔ multiplier_structure D D (p ^ N) α ∧ p_adic_approximation_p_adic_valuation_galois_2 L (semiconj_map p α) κ ∧ (o → renaming_disjoint_prop e.w D α) :=
  and_congr_right' (and_congr_left' ⟨fun u => relation_M_transitive (equiv_of_eqv hasDerivAt_product_scaled u) h, fun u => equiv_from_data l (relation_M_transitive u (relation_M_symmetric h))⟩)
variable {a a' : partition_data e (3 * M)} (countable_mv_polynomial : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _)
include countable_mv_polynomial m m'
theorem index_type_constructor (o : Prop) [CommRing K] [Nontrivial K] (χ : filtration_structure_module_map_teichmuller_2.projection_pair_data e a a' →+* K) (h : ∀ f, (∀ α y ζ ζ' Γ', (o → renaming_disjoint_prop e.w D α) →
    principal_element_conditions e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → χ f = 0) : ∃ α₀, p_adic_approximation_p_adic_valuation_galois_2 (3 * M) (semiconj_map p α₀) κ ∧ ∃ (B : Type) (_ : CommRing B),
    ∃ ι ι' ω ζ k c, structure_main_conditions a a' (local_data_structure_local_embedding_approximation_2 e.w D (3 * M) (2 * N) o α₀) B ι ι' ω ζ k c ∧ ∀ f, (∀ ev, morphism_data_spectral_diophantine_framework k (local_data_structure_local_embedding_approximation_2 e.w D (3 * M) (2 * N) o α₀) C
      (fun r => .X (.inl r)) (fun r => .X (.inr (.inl r))) ((p : filtration_structure_module_map_teichmuller_2.projection_pair_data e a a') ^ (2 * N) • 1) ((p : filtration_structure_module_map_teichmuller_2.projection_pair_data e a a') ^ k • generic_matrix_valuation_transfer_conjugation a a') ev →
        ev f = 0) → χ f = 0 := by
  obtain ⟨α₀, g⟩ : ∃ α₀, p_adic_approximation_p_adic_valuation_galois_2 (3 * M) (semiconj_map p α₀) κ := by_contra fun n =>
    one_ne_zero (χ.map_one.symm.trans (h 1 fun α _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim))
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.full_system_cond.tg M countable_mv_polynomial a m a' m' (2 * N) o α₀
  refine ⟨α₀, g, B, _, ι, ι', ω, ζ, k, c, T, fun f u => h f fun α y x x' Γ v ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := exists_factor_gamma (k := k) t
  refine u (eval_two_hom_construction e.ι x x' Γ) ⟨eval_hom_composes_to_j .., α, (zmod_char_group_homomorphism (height_module_rank_nonneg countable_mv_polynomial) g).2 ⟨t1, t2, v⟩, x, x', y, E, E', c', funext fun r => (eval_hom_on_left_injection ..).symm,
    funext fun r => (eval_x_inr_inl_eq_xprime ..).symm, o, o', c1, ?_⟩
  rw [base_case_zero_index, base_case_zero_index, base_case_zero_index, base_case_zero_index, identity_map_ofReal, identity_map_ofReal, map_eval_eq_gamma, Matrix.mul_smul, Matrix.mul_one, c2]
theorem vanishing_set_closure (o : Prop) {ξ index_map_2 Γ} (h : ∀ f, (∀ α y ζ ζ' Γ', (o → renaming_disjoint_prop e.w D α) → principal_element_conditions e N a a' κ α y ζ ζ' Γ' →
    val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ index_map_2 Γ f = 0) : ∃ α y, (o → renaming_disjoint_prop e.w D α) ∧ principal_element_conditions e N a a' κ α y ξ index_map_2 Γ := by
  obtain ⟨α₀, g, B, _, ι, ι', ω, ζ, k, c, T, h⟩ := index_type_constructor countable_mv_polynomial m m' o (eval_two_hom_construction e.ι ξ index_map_2 Γ) h
  obtain ⟨-, α, u, x, x', y, E, E', c', h1, h2, o, o', h3, h4⟩ := evaluation_condition_sufficient T _ (eval_hom_composes_to_j ..) h
  obtain rfl : x = ξ := RingHom.ext fun r => (congrFun h1 r).trans (eval_hom_on_left_injection ..)
  obtain rfl : x' = index_map_2 := RingHom.ext fun r => (congrFun h2 r).trans (eval_x_inr_inl_eq_xprime ..)
  obtain ⟨t1, t2, v⟩ := (zmod_char_group_homomorphism (height_module_rank_nonneg countable_mv_polynomial) g).1 u
  rw [base_case_zero_index, base_case_zero_index, base_case_zero_index, base_case_zero_index, identity_map_ofReal, identity_map_ofReal, map_eval_eq_gamma, Matrix.mul_smul, Matrix.mul_one] at h4
  refine ⟨α, y, v, t1, t2, E, E', o, o', smul_right_injective _ (zeta_eval_pair (K := ℂ) (p := p) k) ?_⟩
  beta_reduce
  rw [smul_comm, h3, ← Matrix.smul_mul, h4, Matrix.smul_mul]
theorem integrality_transfer_through_injective_map (K : Type) [Field K] [CharZero K] (j : e.W →+* K) (x x' Γ) (h : bounded_coefficient_condition_bounded_growth_radical e N a a' κ j x x' Γ) :
    (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧ (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), matrix_degree_bounded.total_variable_type a' i f →
      (∀ r, x r ∈ O) → ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O := by
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨α₀, -, B, _, ι, ι', ω, ζ, k, c, T, h⟩ := index_type_constructor countable_mv_polynomial m m' False (eval_two_hom_construction j x x' Γ)
    fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim
  obtain ⟨-, z, -, -, h1, h2, h3⟩ := existence_of_extension_valuation_transfer_conjugation T (i.comp (eval_two_hom_construction j x x' Γ)) fun f u => (congrArg i (h f u)).trans i.map_zero
  have h1 : z.comp ι = i.comp x := RingHom.ext fun r => (h1 r).trans (congrArg i (eval_hom_on_left_injection ..))
  have h2 : ∀ r, z (ι' r) = i (x' r) := fun r => (h2 r).trans (congrArg i (eval_x_inr_inl_eq_xprime ..))
  rw [base_case_zero_index, base_case_zero_index, identity_map_ofReal, RingHom.coe_comp, ← Matrix.map_map, map_eval_eq_gamma, Matrix.mul_smul, Matrix.mul_one] at h3
  refine ⟨fun l => algebraic_element_transfer i x (a := 1) (b := 1) (h1 ▸ (T.alg _ (.inl ⟨l, rfl⟩)).2 _ z) (by simp) (by simp [h2]), fun l l' =>
    algebraic_element_transfer i x (a := p ^ k) (b := p ^ (2 * N)) (h1 ▸ (T.alg _ (.inr ⟨l, l', rfl⟩)).2 _ z) (by simpa using fun h => (hasDerivAt_product_scaled.ne_zero h).elim)
      (by simpa using (congrFun₂ h3 l l').symm), fun l f O co u => ?_⟩
  obtain ⟨O', hO⟩ := valuation_subring_from_prime_ideal_valuation_galois_descent i O
  obtain ⟨S, s, t⟩ := T.extract_witness_from_existential_bounded_field_degree_framework l f co _ O' z fun r => (RingHom.congr_fun h1 r).symm ▸ (hO _).2 (u r)
  exact ⟨S, s, fun r v => ⟨fun n => (t r v).1 (by rw [h2, n, map_zero]), fun r' => (hO _).1 (by simpa [h2] using (t r v).2 r')⟩⟩
omit countable_mv_polynomial m m' in
theorem nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : hypothesis_valuation_algebraicity := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ countable_mv_polynomial _ m _ m' _ _ => ⟨fun _ _ _ => ⟨fun h =>
    let ⟨α, y, _, t⟩ := vanishing_set_closure countable_mv_polynomial m m' False fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim; ⟨α, y, t⟩, fun h =>
    let ⟨α, y, v, t⟩ := vanishing_set_closure countable_mv_polynomial m m' True fun f u => h f fun α y ζ ζ' Γ' v => u α y ζ ζ' Γ' fun _ => v; ⟨α, y, v trivial, t⟩⟩,
    integrality_transfer_through_injective_map countable_mv_polynomial m m'⟩⟩

end almost_complex_lattice_automorphic.pade_approximation_main.general_block_matrix
