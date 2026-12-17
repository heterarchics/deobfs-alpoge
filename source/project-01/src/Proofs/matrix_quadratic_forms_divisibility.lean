import Proofs.matrix_quadratic_forms
import Proofs.computable_lattice_bounds
import Proofs.computable_fn_closure

namespace matrix_quadratic_forms_2

open Matrix galois_stabilizer_spec

section finite_generation_integral_matrices
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' j'' : Matrix κ κ ℝ} {E E' a a' b b' f f' h : Matrix κ κ ℤ}
  {k k' : ℕ}

private theorem trace_pairing_representative.val_aeval_dvd (hd : trace_pairing_representative j k) (hk : k ∣ k') : trace_pairing_representative j k' := fun φ => by
  obtain ⟨c, rfl⟩ := hk
  obtain ⟨b, hb⟩ := hd φ
  refine ⟨c • b, fun a => ?_⟩
  rw [AddSubmonoidClass.coe_nsmul, mul_smul_comm, trace_smul, hb a, nsmul_eq_mul]
  push_cast
  ring

private theorem polarization_condition_matrix_quadratic_forms_2.val_aeval_dvd (hE : polarization_condition_matrix_quadratic_forms_2 j E k) (hk : k ∣ k') : polarization_condition_matrix_quadratic_forms_2 j E k' := by
  obtain ⟨c, rfl⟩ := hk
  obtain ⟨E', h_k_exists_2⟩ := hE.exponent
  exact ⟨hE.alternating, hE.positive, c • E', by rw [smul_mul_assoc, h_k_exists_2, smul_smul, mul_comm]⟩

omit [DecidableEq κ] in
private theorem int_matrix_map_mul_matrix_quadratic_forms_2 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem int_matrix_inverse_maps_to_ring (R : Type) [Ring R] (hab : a * b = 1) :
    a.map ((↑) : ℤ → R) * b.map (↑) = 1 := by
  rw [← int_matrix_map_mul_matrix_quadratic_forms_2, hab, Matrix.map_one _ Int.cast_zero Int.cast_one]

omit [DecidableEq κ] in
private theorem intertwining_matrix.mul (ha : intertwining_matrix j' j'' a) (hb : intertwining_matrix j j' b) : intertwining_matrix j j'' (a * b) := by
  unfold intertwining_matrix at *
  rw [int_matrix_map_mul_matrix_quadratic_forms_2, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

private theorem intertwining_matrix.inv_2 (ha : intertwining_matrix j j' a) (hab : a * b = 1) : intertwining_matrix j' j b := by
  unfold intertwining_matrix at *
  have h1 := int_matrix_inverse_maps_to_ring ℝ hab
  have h2 := mul_eq_one_comm.1 h1
  calc b.map (↑) * j' = b.map (↑) * (j' * a.map (↑)) * b.map (↑) := by rw [mul_assoc, mul_assoc, h1, mul_one]
    _ = j * b.map (↑) := by rw [← ha, ← mul_assoc, h2, one_mul]

private def reduce_matrix_mod_N (κ : Type) [Fintype κ] [DecidableEq κ] (N : ℕ+) :
    Matrix κ κ modular_ring_type →+* Matrix κ κ (ZMod N) :=
  (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N).mapMatrix

private theorem reduce_mod_N_idempotent (N : ℕ+) (a : Matrix κ κ ℤ) : reduce_matrix_mod_N κ N (a.map (↑)) = a.map (↑) := rfl

private theorem unit_conjugacy_uniqueness (hE : polarization_condition_matrix_quadratic_forms_2 j E k) (k₀ : k ≠ 0) (hf : h * f = 1) (torus_section : intertwining_matrix j j' f)
    (h_conj_witness_2 : intertwining_matrix j j' f') (keep : fᵀ * E' * f = E) {r r' : Matrix κ κ modular_ring_type} (hr : IsUnit r) {c : modular_ring_type}
    (inv : modular_polarization_relation r c E E) (inv' : modular_polarization_relation r' c E' E') (conj : galois_theta_compatibility r r' f f') {N : ℕ+}
    (hN : 3 ≤ (N : ℕ)) (table : reduce_matrix_mod_N κ N r' * f.map (↑) = f.map (↑) * reduce_matrix_mod_N κ N r) : f' = f := by
  have hf' : f * h = 1 := mul_eq_one_comm.1 hf
  unfold galois_theta_compatibility at conj
  unfold modular_polarization_relation at inv inv'
  have mod : f'.map ((↑) : ℤ → ZMod N) = f.map (↑) := by
    have := congrArg (reduce_matrix_mod_N κ N) conj
    rw [map_mul, map_mul, reduce_mod_N_idempotent, reduce_mod_N_idempotent, table] at this
    exact ((hr.map (reduce_matrix_mod_N κ N)).mul_right_cancel this).symm
  have h_tau_10 : f'ᵀ * E' * f' = E := by
    refine modular_ring_type.phi_component_injective (hr.mul_right_cancel (((isUnit_transpose r).2 hr).mul_left_cancel ?_))
    have h1 : rᵀ * ((f'ᵀ * E' * f').map (↑) * r) =
        (f'.map (↑) * r)ᵀ * E'.map ((↑) : ℤ → modular_ring_type) * (f'.map (↑) * r) := by
      simp only [int_matrix_map_mul_matrix_quadratic_forms_2, transpose_mul, transpose_map, mul_assoc]
    have h2 : (r' * f.map (↑))ᵀ * E'.map ((↑) : ℤ → modular_ring_type) * (r' * f.map (↑)) =
        (f.map (↑))ᵀ * (r'ᵀ * E'.map (↑) * r') * f.map (↑) := by
      simp only [transpose_mul, mul_assoc]
    rw [h1, ← conj, h2, inv', ← mul_assoc, inv, ← keep]
    simp only [int_matrix_map_mul_matrix_quadratic_forms_2, transpose_map, mul_smul_comm, smul_mul_assoc]
  have back : hᵀ * E * h = E' := by
    calc hᵀ * E * h = (f * h)ᵀ * E' * (f * h) := by simp only [← keep, transpose_mul, mul_assoc]
      _ = E' := by rw [hf', transpose_one, one_mul, mul_one]
  have one : h * f' = 1 := hE.c_eq_one_mod_n k₀ (diag_iff_mem.1 ((torus_section.inv_2 hf').mul h_conj_witness_2))
    (by calc (h * f')ᵀ * E * (h * f') = f'ᵀ * (hᵀ * E * h) * f' := by simp only [transpose_mul, mul_assoc]
          _ = E := by rw [back, h_tau_10])
    hN (by rw [int_matrix_map_mul_matrix_quadratic_forms_2, mod, int_matrix_inverse_maps_to_ring _ hf])
  rw [← one_mul f', ← hf', mul_assoc, one, mul_one]

private def twisted_rep_mod_N {G : Type} [Group G] (ρ : G →* Matrix κ κ modular_ring_type) (N : ℕ+) (hab : a * b = 1) :
    G →* Matrix κ κ (ZMod N) where
  toFun s := a.map (↑) * reduce_matrix_mod_N κ N (ρ s) * b.map (↑)
  map_one' := by rw [map_one, map_one, mul_one, int_matrix_inverse_maps_to_ring _ hab]
  map_mul' s t := by
    have := int_matrix_inverse_maps_to_ring (ZMod N) (mul_eq_one_comm.1 hab)
    rw [map_mul, map_mul]
    calc _ = a.map (↑) * reduce_matrix_mod_N κ N (ρ s) * (b.map (↑) * a.map (↑)) * reduce_matrix_mod_N κ N (ρ t) * b.map (↑) := by
          rw [this, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

private theorem twisted_rep_trivial_element {G : Type} [Group G] {ρ : G →* Matrix κ κ modular_ring_type} {N : ℕ+} (hab : a * b = 1) {s : G}
    (hs : (ρ s).map (· N) = 1) : twisted_rep_mod_N ρ N hab s = 1 := by
  change a.map (↑) * (ρ s).map (· N) * b.map (↑) = 1
  rw [hs, mul_one, int_matrix_inverse_maps_to_ring _ hab]

private theorem twisted_rep_intertwining {G : Type} [Group G] {ρ ρ' : G →* Matrix κ κ modular_ring_type} {N : ℕ+}
    (hab : a * b = 1) (hab' : a' * b' = 1) (h : twisted_rep_mod_N ρ N hab = twisted_rep_mod_N ρ' N hab') (s : G) :
    reduce_matrix_mod_N κ N (ρ' s) * (b' * a).map (↑) = (b' * a).map (↑) * reduce_matrix_mod_N κ N (ρ s) := by
  have h0 : a.map (↑) * reduce_matrix_mod_N κ N (ρ s) * b.map (↑) = a'.map (↑) * reduce_matrix_mod_N κ N (ρ' s) * b'.map (↑) :=
    DFunLike.congr_fun h s
  have h1 := int_matrix_inverse_maps_to_ring (ZMod N) (mul_eq_one_comm.1 hab)
  have h2 := int_matrix_inverse_maps_to_ring (ZMod N) (mul_eq_one_comm.1 hab')
  rw [int_matrix_map_mul_matrix_quadratic_forms_2]
  calc _ = b'.map (↑) * (a'.map (↑) * reduce_matrix_mod_N κ N (ρ' s) * b'.map (↑)) * a.map (↑) := by
        simp only [← mul_assoc, h2, one_mul]
    _ = _ := by rw [← h0]; simp only [mul_assoc, h1, mul_one]

end finite_generation_integral_matrices

private theorem abelian_variety_multiplicative_structure.elliptic_law_mod_p_trivial {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g : ℕ} (F : abelian_variety_multiplicative_structure A e g)
    {w : rule_entry K} (E : padic_data w) (good : ramification_condition_ramification_uniformization A w) {N : ℕ+} (hN : (N : ℕ) < E.p) {s : stabilizer_of_intermediate_field K} (hs : p_adic_power_condition E.e 1 s.1) :
    (F.law s).map (· N) = 1 := by
  have hw : ¬ derivation_structure_standard_etale_charts w (N : ℕ) := fun h => by
    have := (E.above _).1 h
    have e1 : E.e ((((N : ℕ) : ℤ) : NumberField.RingOfIntegers K) : K) = (((N : ℕ) : ℚ_[E.p]) : PadicAlgCl E.p) := by
      simp
    rw [e1, PadicAlgCl.norm_extends, Padic.norm_natCast_lt_one_iff] at this
    exact (Nat.le_of_dvd N.pos this).not_gt hN
  have zero : ∀ m : frobenius_energy_measure g → ℤ, F.torsion (fun i => m i) = 0 := fun m => by
    have := (F.frobenius_action s 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [← this, show (fun _ : frobenius_energy_measure g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero]
  refine ext_of_mulVec_single fun i => ?_
  have := (F.frobenius_action s N (Pi.single i 1) (Pi.single i 1)).1 (good s ⟨E, hs⟩ N _ hw (by
    rw [← map_nsmul, ← zero (Pi.single i 1)]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N.ne_zero)]))
  have e2 : (fun l => ((Pi.single i 1 : frobenius_energy_measure g → ℤ) l : ZMod N)) = Pi.single i 1 := by
    funext l
    simp [Pi.single_apply]
  rwa [e2, ← one_mulVec (Pi.single i 1 : frobenius_energy_measure g → ZMod N), mulVec_mulVec, mul_one] at this

variable {β : ℕ → ℕ}

theorem computable_beta_witness (hβ : Computable β) (l : motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_2) (c : motive_character_law_compatibility) (b : computable_complex_factorial_bound β)
    (i : bounded_integral_motive_existence) : computable_characteristic_bound β := by
  obtain ⟨H, hH, b⟩ := b
  obtain ⟨I, hI, i⟩ := i
  refine ⟨fun n => I (H n + 2 * β n), hI.comp (by fun_prop), fun n K _ A e g F hb hg hK good χ hχ => ?_⟩
  obtain ⟨hd, E, hE⟩ := b n K A e g F hb hg hK good
  have hdvd : (H n).factorial ∣ (H n + 2 * β n).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact i _ _ F.complex F.law χ E _ (by simp; omega) (hd.val_aeval_dvd hdvd) (hE.val_aeval_dvd hdvd) (c K A e g F χ hχ E _ hE)
    fun s a ha => (l K A A e g F F a ha).1 s

theorem computable_beta_extension (hβ : Computable β) (f : motive_exists_character_and_torsion_finiteness) (l : motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_2) (r : computable_characteristic_bound β)
    (p : computable_finite_set_bound β) (t : bounded_character_group_finiteness) : computable_uniform_bound_matrix_quadratic_forms β := by
  classical
  obtain ⟨H, hH, r⟩ := r
  obtain ⟨P, hP, p⟩ := p
  obtain ⟨T, hT, t⟩ := t
  refine ⟨fun n => P n (H n) * T (3 ^ (2 * β n * (2 * β n)) + n + 3),
    number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (hP.comp Computable.id hH) (hT.comp (by fun_prop)), fun n g hg K _ A hd hD hA good => ?_⟩
  obtain ⟨h_le_min, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := f K
  let e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := algebraic_closure_Q_galois_stabilizer_arithmetic) (M := ℂ)).toRingHom
  have F : ∀ i, abelian_variety_multiplicative_structure (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨S, hS, p⟩ := p n (H n)
  have hn : n + 3 ≤ 3 ^ (2 * β n * (2 * β n)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ := t (3 ^ (2 * β n * (2 * β n)) + n + 3) K (Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => r n K (A i) e g (F i) h_le_min hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha h_linear_map h_weyl_norm using fun i => p K (A i) e g (F i) h_le_min hg ⟨hd, hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, twisted_rep_mod_N (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z morphism_evaluation_at_points s hs => twisted_rep_trivial_element _ (morphism_evaluation_at_points s hs))
    fun w E s hp hs => twisted_rep_trivial_element _ ((F i).elliptic_law_mod_p_trivial E (good i w E ((le_of_add_le_left hn).trans_lt hp))
      (N := 3) ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, kernel_nonzero, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := S g ×ˢ U)
    (f := fun i => (x i, twisted_rep_mod_N (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, h_norm_sq_nonneg⟩ := Prod.mk.inj heq
  have lin : intertwining_matrix (F i).complex (F i').complex (b i' * a i) := ((h_linear_map i').inv_2 (hb i')).mul (hxx ▸ h_linear_map i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← h_weyl_norm i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, h_weyl_norm i]
  obtain ⟨conj, iso⟩ := l K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', h_conj_witness_2, cf'⟩ := conj s
    rwa [unit_conjugacy_uniqueness (hE i) (Nat.factorial_ne_zero _) inv lin h_conj_witness_2 keep ((Group.isUnit s).map (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (twisted_rep_intertwining (hb i) (hb i') h_norm_sq_nonneg s)] at cf'
  exact ⟨i, i', kernel_nonzero, u, φ, hφ⟩

theorem identity_implies (h : computable_uniform_bound_matrix_quadratic_forms id) : bounded_search_property_matrix_quadratic_forms_2 :=
  h.imp fun _ hB => ⟨hB.1, fun n g hg => by simpa using hB.2 n g hg⟩

theorem constant_implies (h : ∀ b, computable_uniform_bound_matrix_quadratic_forms fun _ => b) : unbounded_search_property := fun g d => by
  obtain ⟨B, hB, h⟩ := h (g + d)
  exact ⟨fun n => B (n + d), hB.comp (by fun_prop), fun n K _ A hd hD hA good =>
    h (n + d) g (Nat.le_add_right _ _) K A (le_min (hd.trans (Nat.le_add_left _ _)) (by omega)) (by omega) hA
      fun i w E hp => good i w E (by omega)⟩

end matrix_quadratic_forms_2
