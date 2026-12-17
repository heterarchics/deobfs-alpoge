import Proofs.matrix_ring_homomorphism

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.matrix_bound_from_data.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev subgroup_map (N : ℕ) : real_matrix g ℤ →+* real_matrix g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem equiv_mod_iff_map_eq {N : ℕ} {A B : real_matrix g ℤ} : approx_mod_integer N A B ↔ subgroup_map N A = subgroup_map N B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm

theorem kernel_eq_image_pi_smul {D : ℤ} {Z : real_matrix g ℤ} (h : ∀ i j, D ∣ Z i j) : ∃ W, Z = D • W := by
  choose y hy using h
  exact ⟨of y, Matrix.ext hy⟩

theorem zmod_matrix_zero_iff_divisible {N : ℕ} {A : real_matrix g ℤ} : subgroup_map N A = 0 ↔ ∃ W, A = (N : ℤ) • W :=
  ⟨fun h => kernel_eq_image_pi_smul fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (congrFun (congrFun h i) j),
    by
      rintro ⟨W, rfl⟩
      exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 ⟨W i j, rfl⟩⟩

def lattice_span (𝔩 : Lie g) : Submodule ℤ (real_matrix g ℤ) := (𝔩.toSubmodule.restrictScalars ℤ).comap
  (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap

theorem saturation_2 {𝔩 : Lie g} {c : ℤ} (hc : c ≠ 0) {A : real_matrix g ℤ} (h : int_to_rat_matrix (c • A) ∈ 𝔩) : int_to_rat_matrix A ∈ 𝔩 :=
  (𝔩.toSubmodule.smul_mem_iff (show (c : ℚ) ≠ 0 from Int.cast_ne_zero.2 hc)).1 (int_to_rat_smul c A ▸ h)

theorem lie_lattice_rank_equals_finrank (𝔩 : Lie g) : Module.finrank ℤ (lattice_span 𝔩) = Module.finrank ℚ 𝔩 := by
  let b := Module.Free.chooseBasis ℤ (lattice_span 𝔩)
  let f : lattice_span 𝔩 →ₗ[ℤ] real_matrix g ℚ :=
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap ∘ₗ (lattice_span 𝔩).subtype
  have h1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (b.linearIndependent.map' f
    (LinearMap.ker_eq_bot.2 fun a b h => Subtype.ext (intEmbed_injective h)))
  have h2 : Submodule.span ℚ (Set.range (f ∘ b)) = 𝔩.toSubmodule := le_antisymm
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (b i).2)) fun A hA => by
      obtain ⟨m, B, hm, e⟩ := loc_scale A
      have hB : int_to_rat_matrix B ∈ 𝔩.toSubmodule := e ▸ Submodule.smul_mem _ _ hA
      rw [← Submodule.smul_mem_iff _ hm, ← e]
      change f ⟨B, hB⟩ ∈ _
      rw [← b.sum_repr ⟨B, hB⟩, map_sum]
      exact sum_mem fun i _ => by
        rw [map_smul]; exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  rw [Module.finrank_eq_card_chooseBasisIndex, ← finrank_span_eq_card h1, h2]
  rfl

def lam (N : ℕ) (𝔩 : Lie g) : AddSubgroup (real_matrix g (ZMod N)) :=
  ((subgroup_map N).toAddMonoidHom.comp (lattice_span 𝔩).subtype.toAddMonoidHom).range

theorem lie_lattice_mod_N_cardinality {N : ℕ} (hN : 0 < N) (𝔩 : Lie g) : Nat.card (lam N 𝔩) = N ^ Module.finrank ℚ 𝔩 := by
  rw [lam, ← AddSubgroup.index_ker, ← lie_lattice_rank_equals_finrank, ← AddSubgroup.index_range_nsmul]
  refine congrArg _ (AddSubgroup.ext fun A => zmod_matrix_zero_iff_divisible.trans ⟨fun ⟨W, h⟩ => ?_, fun ⟨W, h⟩ =>
    ⟨W.1, (congrArg Subtype.val h).symm.trans (natCast_zsmul _ _).symm⟩⟩)
  exact ⟨⟨W, saturation_2 (Int.natCast_ne_zero.2 hN.ne') (h ▸ A.2)⟩,
    Subtype.ext ((natCast_zsmul _ _).symm.trans h.symm)⟩

theorem lift_2 {u u' : ℕ → real_matrix g ℤ} {𝔩 coset_elem : Lie g} (h : ∀ N, 0 < N → approx_mod_integer N (u' N * u N) 1)
    (hc : permutation_agreement_data u (succ_from_bound 𝔩) (succ_from_bound coset_elem)) (hr : Module.finrank ℚ coset_elem = Module.finrank ℚ 𝔩) :
    permutation_agreement_data u' (succ_from_bound coset_elem) (succ_from_bound 𝔩) := fun N hN A' hA' => by
  have : NeZero N := ⟨hN.ne'⟩
  have h1 := equiv_mod_iff_map_eq.1 (h N hN)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  obtain ⟨⟨_, ⟨A, hA⟩, rfl⟩, e⟩ := ((Nat.bijective_iff_injective_and_card (fun x : lam N 𝔩 =>
    (⟨subgroup_map N (u N) * x * subgroup_map N (u' N), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc N hN A hA
      refine ⟨⟨B, hB⟩, show subgroup_map N B = subgroup_map N (u N) * subgroup_map N A * subgroup_map N (u' N) from ?_⟩
      rw [← map_mul, equiv_mod_iff_map_eq.1 e, map_mul, mul_assoc, h2, mul_one]⟩ : lam N coset_elem))).2
    ⟨fun x y e => Subtype.ext (by
      have := congrArg (fun z => subgroup_map N (u' N) * z.1 * subgroup_map N (u N)) e
      simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (subgroup_map N (u' N)) (subgroup_map N (u N)), mul_one] using this),
      by rw [lie_lattice_mod_N_cardinality hN, lie_lattice_mod_N_cardinality hN, hr]⟩).2 ⟨_, ⟨A', hA'⟩, rfl⟩
  refine ⟨A, hA, equiv_mod_iff_map_eq.2 ?_⟩
  rw [map_mul, map_mul, ← show subgroup_map N (u N) * subgroup_map N A * subgroup_map N (u' N) = subgroup_map N A' from congrArg Subtype.val e,
    ← mul_assoc, ← mul_assoc, h1, one_mul]

theorem trace_identity_mod_N {N : ℕ} {A B Y : real_matrix g ℤ} (h : (((N : ℚ) • int_to_rat_matrix A - int_to_rat_matrix B) * int_to_rat_matrix Y).trace = 0) :
    N * (A * Y).trace = (B * Y).trace := by
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, ← int_to_rat_mul, ← int_to_rat_mul, int_to_rat_trace_commutes, int_to_rat_trace_commutes,
    smul_eq_mul, sub_eq_zero] at h
  exact_mod_cast h

theorem trace_congruence_mod_N {N : ℕ} {a a' x x' y y' : real_matrix g ℤ} (h : approx_mod_integer N (a' * a) 1) (hx : approx_mod_integer N (a * x) (x' * a))
    (hy : approx_mod_integer N (a' * y') (y * a')) : (N : ℤ) ∣ (x' * y').trace - (x * y).trace := by
  simp only [equiv_mod_iff_map_eq, map_mul, map_one] at h hx hy
  rw [← trace_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine (AddMonoidHom.map_trace (Int.castRingHom (ZMod N)) _).trans ?_
  change (subgroup_map N (x' * y' - x * y)).trace = 0
  rw [map_sub, map_mul, map_mul, trace_sub, ← mul_one (subgroup_map N x'), ← mul_eq_one_comm.1 h, ← mul_assoc,
    ← hx, mul_assoc, hy, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, h, one_mul, sub_self]

theorem nat_index_eq : threshold_at_least_one_diophantine_approximation := fun g u u' 𝔩 coset_elem h hc hr => by
  refine ⟨lift_2 h hc hr, fun X D ⟨hX, dX⟩ ⟨hD, lifted_derivation⟩ => ⟨hX, fun A' => ?_⟩⟩
  obtain ⟨etale_lifting, rho_inv_mul_eq_one, one_le_two_pow_nat⟩ := lifted_derivation A'
  obtain ⟨e_base_sequence, m0, approx_zero_diophantine_approximation_main_3⟩ := dX (u' D * A' * u D)
  obtain ⟨symmetry_condition, m1, c1⟩ := hc D hD e_base_sequence m0
  have norm_quotient_bound : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hD.ne'
  have implication_chain_14 : (X : ℤ) • etale_lifting ∈ lattice_span coset_elem := Submodule.smul_mem _ _ rho_inv_mul_eq_one
  have mZ := sub_mem implication_chain_14 (Submodule.smul_mem (lattice_span coset_elem) (D : ℤ) (x := symmetry_condition) m1)
  obtain ⟨W, hW⟩ := kernel_eq_image_pi_smul (D := D) (Z := (X : ℤ) • etale_lifting - (D : ℤ) • symmetry_condition) fun i j => by
    obtain ⟨Y', mY', h_lifted_deriv⟩ := lifted_derivation (single j i 1)
    obtain ⟨Y, def_height_bounds_and_constructions_5, discriminant_coeff⟩ := lift_2 h hc hr D hD Y' mY'
    have e1 := trace_identity_mod_N (h_lifted_deriv _ mZ)
    rw [trace_single_mul, one_smul, trace_mul_comm, sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc,
      trace_smul, trace_smul, ← trace_identity_mod_N (one_le_two_pow_nat _ mY'), smul_eq_mul, smul_eq_mul, mul_left_comm, ← mul_sub,
      mul_right_inj' norm_quotient_bound] at e1
    have e2 := trace_congruence_mod_N (x := u' D * A' * u D) (x' := A') (h D hD) (equiv_mod_iff_map_eq.2 (by
      have h1 := equiv_mod_iff_map_eq.1 (h D hD)
      simp only [map_mul, map_one] at h1 ⊢
      rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h1, one_mul])) discriminant_coeff
    convert dvd_sub (e2.mul_left X) (trace_congruence_mod_N (h D hD) c1 discriminant_coeff) using 1
    rw [e1, ← trace_identity_mod_N (approx_zero_diophantine_approximation_main_3 _ def_height_bounds_and_constructions_5)]
    ring
  rw [sub_eq_iff_eq_add', ← smul_add] at hW
  refine ⟨symmetry_condition + W, saturation_2 norm_quotient_bound (hW ▸ implication_chain_14), fun Y hY => ?_⟩
  replace hW := congrArg int_to_rat_matrix hW
  rw [int_to_rat_smul, int_to_rat_smul, Int.cast_natCast, Int.cast_natCast] at hW
  rw [← smul_eq_zero_iff_right (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne'), ← trace_smul,
    ← smul_mul_assoc, smul_sub, ← hW, smul_comm, ← smul_sub, smul_mul_assoc, trace_smul, one_le_two_pow_nat Y hY, smul_zero]

end matrix_quadratic_form_bounds.matrix_bound_from_data.T
