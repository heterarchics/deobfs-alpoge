import Proofs.lattice_height_factorial_bound

namespace matrix_quadratic_forms_2.factorial_growth_bounds_and_computability

open galois_stabilizer_spec NumberField Module Height discriminant_bound_number_field in
theorem finite_bound_galois_representations : ∀ (n : ℕ) (K : field_structure_def) [NumberField K] (G : Type) [Monoid G]
    [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
    ∃ S : Finset (stabilizer_of_intermediate_field K →* G), S.card ≤ aux_func_n_power_self n ∧ ∀ ρ : stabilizer_of_intermediate_field K →* G,
      (∃ Z : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ s : stabilizer_of_intermediate_field K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
      (∀ (w : rule_entry K) (E : padic_data w) (s : stabilizer_of_intermediate_field K), n < E.p → p_adic_power_condition E.e 1 s.1 → ρ s = 1) → ρ ∈ S := by
  classical
  unfold aux_func_n_power_self
  intro n K _ G _ _ hK hG
  obtain ⟨Z, c, m⟩ := roots_bounded_by_polynomial_list (bounded_integer_lists_iterated ((tower_height_bound_matrix_quadratic_forms n * tower_height_bound_matrix_quadratic_forms n) ^ tower_height_bound_matrix_quadratic_forms n *
    2 ^ tower_height_bound_matrix_quadratic_forms n * tower_height_bound_matrix_quadratic_forms n ^ tower_height_bound_matrix_quadratic_forms n) (tower_height_bound_matrix_quadratic_forms n + 1))
  rw [← bound_sum_length] at c
  let ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : stabilizer_of_intermediate_field K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : stabilizer_of_intermediate_field K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := number_field_existence_bounded_height hK hG h u
  have mem (s : stabilizer_of_intermediate_field K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ := integer_relation_from_height_bound (ι.comp (s.1.toRingHom.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : stabilizer_of_intermediate_field K, ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : stabilizer_of_intermediate_field K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, h_sl2_point⟩ := q' s
  rw [z₂, h_sl2_point, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι (s.1 b')).trans z₃))]

open Matrix

variable {β n S : ℕ}

theorem existence_property_with_lattice_matrix.matrix_factorization_bound_factorial_growth_bounds_and_computability (s : existence_property_with_lattice_matrix β n S) (k : ℕ) :
    ∃ R : ∀ g, Finset (Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ × Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ),
      (∀ g, (R g).card ≤ aux_func_summation β S k) ∧ bounded_finrank_property_transfer β n fun {_ _ _ g} F =>
        ∀ E, polarization_condition_matrix_quadratic_forms_2 F.complex E k.factorial → ∃ x ∈ R g, ∃ a, IsUnit a ∧ intertwining_matrix F.complex x.1 a ∧
          aᵀ * x.2 * a = E := by
  classical
  obtain ⟨low, q⟩ := And.intro (s.factorial_matrix_bound k) computable_height_bound_matrix_quadratic_forms_3
  obtain ⟨M, e, M₀, z_sub_x_ne_zero, level⟩ : ∃ M : ℕ → ℕ, (∀ g, 8 * bounding_constant_definition g = M g) ∧ (∀ g, M g ≠ 0) ∧ (∀ g, 8 ∣ M g) ∧
      ∀ g, bounding_constant_definition g ∣ M g :=
    ⟨_, fun _ => rfl, fun g => by unfold bounding_constant_definition; positivity, fun _ => dvd_mul_right _ _,
      fun _ => dvd_mul_left _ _⟩
  obtain ⟨Y, y⟩ : ∃ Y : ℕ → ℕ, ∀ g,
    iterated_bound_fn (β + M g + k.factorial) + aux_func_bSk_composite β S k + (g + g + 1 + M g) = Y g := ⟨_, fun _ => rfl⟩
  have sum : ∀ g ≤ β, height_bound_exponent_matrix_quadratic_forms g (M g) (3 ^ (eval_with_offset (Y g) + Y g)) * 2 ^ k.factorial ^ (g + g) ≤
      aux_func_summation β S k := fun g o => by
    simp only [aux_func_summation, e, y]
    exact Finset.single_le_sum (f := fun g => height_bound_exponent_matrix_quadratic_forms g (M g) (3 ^ (eval_with_offset (Y g) + Y g)) *
      2 ^ k.factorial ^ (g + g)) (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  generalize aux_func_summation β S k = B, aux_func_bSk_composite β S k = G, eval_with_offset = Q at low q y sum ⊢
  clear s
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose R c m using fun g =>
    bounded_height_matrix_approximation (M₀ g) (z_sub_x_ne_zero g) (level g) (3 ^ (Q (Y g) + Y g))
  choose S' c' m' using fun g => finite_hitting_set_from_pigeonhole (R g ×ˢ Finset.univ)
    fun x y t => compatible_polarization_data_matrix_quadratic_forms_3.unique_2 (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum g hg))
      rw [Finset.card_product]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, affine_transform, f⟩ := full_factorization_with_polarization F.period_complex hE.alternating hE.positive
  obtain ⟨E', h_k_exists_2⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, h_k_exists_2]
  have cast (m : frobenius_energy_measure _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ extend_omega Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← affine_transform, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : lattice_matrix_approximation F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, inverse_matrix_commutes k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((extend_omega Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low K A _ _ _ _ hb hg hK good F.schematization_data_2 Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ := cover.descent_to_intermediate_field k₀ (M₀ (galois_stabilizer_spec.dim A)) (z_sub_x_ne_zero _) hb hg good F.schematization_data_2
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mul_height_from_log_height ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero (M₀ _) deg z.symm_implies
      (small.mono (y _ ▸ le_add_right le_add_self)) (matrix_integral_factorization_condition_holds _)).trans (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (construct_compatible_data d (affine_transform ▸ F.period_complex) f i t u)

open galois_stabilizer_spec
open private twisted_rep_mod_N twisted_rep_trivial_element abelian_variety_multiplicative_structure.elliptic_law_mod_p_trivial intertwining_matrix.mul intertwining_matrix.inv_2 unit_conjugacy_uniqueness
  twisted_rep_intertwining from Proofs.matrix_quadratic_forms_divisibility

theorem existence_property_with_lattice_matrix.scaled_j (s : existence_property_with_lattice_matrix β n S) : ∀ g ≤ β, exists_conjugate_pair g (min β n) n (aux_func_final_composite β n S) := by
  classical
  unfold aux_func_final_composite
  intro g hg K _ A hd hD hA good
  obtain ⟨h_le_min, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := motive_character_torsion_finiteness_result K
  let e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := algebraic_closure_Q_galois_stabilizer_arithmetic) (M := ℂ)).toRingHom
  have F : ∀ i, abelian_variety_multiplicative_structure (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨R, hS, p⟩ := s.matrix_factorization_bound_factorial_growth_bounds_and_computability (aux_func_bS_composition β S)
  have hn : n + 3 ≤ 3 ^ (2 * β * (2 * β)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ := finite_bound_galois_representations (3 ^ (2 * β * (2 * β)) + n + 3) K (Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => s.character_polynomial_existence K (A i) e g (F i) h_le_min hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha h_linear_map h_weyl_norm using fun i => p K (A i) e g (F i) h_le_min hg ⟨hd, hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, twisted_rep_mod_N (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z morphism_evaluation_at_points s hs => twisted_rep_trivial_element (hb i) (morphism_evaluation_at_points s hs))
    fun w E s hp hs => twisted_rep_trivial_element (hb i) (abelian_variety_multiplicative_structure.elliptic_law_mod_p_trivial (F i) E
      (good i w E ((le_of_add_le_left hn).trans_lt hp)) (N := 3) ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, kernel_nonzero, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := R g ×ˢ U)
    (f := fun i => (x i, twisted_rep_mod_N (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, h_norm_sq_nonneg⟩ := Prod.mk.inj heq
  have lin : intertwining_matrix (F i).complex (F i').complex (b i' * a i) :=
    intertwining_matrix.mul (intertwining_matrix.inv_2 (h_linear_map i') (hb i')) (hxx ▸ h_linear_map i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← h_weyl_norm i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, h_weyl_norm i]
  obtain ⟨conj, iso⟩ := motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', h_conj_witness_2, cf'⟩ := conj s
    rwa [unit_conjugacy_uniqueness (hE i) (Nat.factorial_ne_zero _) inv lin h_conj_witness_2 keep ((Group.isUnit s).map (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (twisted_rep_intertwining (hb i) (hb i') h_norm_sq_nonneg s)] at cf'
  exact ⟨i, i', kernel_nonzero, u, φ, hφ⟩

end matrix_quadratic_forms_2.factorial_growth_bounds_and_computability
