import Proofs.bounded_embedding_density
import Proofs.matrix_quadratic_forms

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open Matrix

section height_bounds_and_polynomial_evaluation
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' j'' : Matrix κ κ ℝ}
    {E E' a a' b b' f f' h : Matrix κ κ ℤ}
  {k k' : ℕ}

omit [DecidableEq κ] in
private theorem int_matrix_map_mul_matrix_quadratic_forms_4 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem int_matrix_inverse_map_cast (R : Type) [Ring R] (hab : a * b = 1) :
    a.map ((↑) : ℤ → R) * b.map (↑) = 1 := by
  rw [← int_matrix_map_mul_matrix_quadratic_forms_4, hab, Matrix.map_one _ Int.cast_zero Int.cast_one]

omit [DecidableEq κ] in
theorem intertwining_matrix.mul (ha : intertwining_matrix j' j'' a) (hb : intertwining_matrix j j' b) : intertwining_matrix j j'' (a * b) := by
  unfold intertwining_matrix at *
  rw [int_matrix_map_mul_matrix_quadratic_forms_4, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

theorem intertwining_matrix.mem_inv_x (ha : intertwining_matrix j j' a) (hab : a * b = 1) : intertwining_matrix j' j b := by
  unfold intertwining_matrix at *
  have h1 := int_matrix_inverse_map_cast ℝ hab
  have h2 := mul_eq_one_comm.1 h1
  calc b.map (↑) * j' = b.map (↑) * (j' * a.map (↑)) * b.map (↑) := by
          rw [mul_assoc, mul_assoc, h1, mul_one]
    _ = j * b.map (↑) := by rw [← ha, ← mul_assoc, h2, one_mul]

def zmod_matrix_ring_hom (κ : Type) [Fintype κ] [DecidableEq κ] (N : ℕ+) :
    Matrix κ κ modular_ring_type →+* Matrix κ κ (ZMod N) :=
  (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N).mapMatrix

private theorem modN_reduction_map_idempotent (N : ℕ+) (a : Matrix κ κ ℤ) :
    zmod_matrix_ring_hom κ N (a.map (↑)) = a.map (↑) := rfl

theorem conjugating_matrix_uniqueness (hE : polarization_condition_matrix_quadratic_forms_2 j E k) (k₀ : k ≠ 0) (hf : h * f = 1)
    (restrict_to_left_component : intertwining_matrix j j' f)
    (h_conj_witness_2 : intertwining_matrix j j' f') (keep : fᵀ * E' * f = E) {r r' : Matrix κ κ modular_ring_type} (hr : IsUnit r)
      {c : modular_ring_type}
    (inv : modular_polarization_relation r c E E) (inv' : modular_polarization_relation r' c E' E')
      (conj : conjugation_compatibility_theta_galois_modular r r' f f') {N : ℕ+}
    (hN : 3 ≤ (N : ℕ))
    (table : zmod_matrix_ring_hom κ N r' * f.map (↑) = f.map (↑) * zmod_matrix_ring_hom κ N r) :
      f' = f := by
  have hf' : f * h = 1 := mul_eq_one_comm.1 hf
  unfold conjugation_compatibility_theta_galois_modular at conj
  unfold modular_polarization_relation at inv inv'
  have mod : f'.map ((↑) : ℤ → ZMod N) = f.map (↑) := by
    have := congrArg (zmod_matrix_ring_hom κ N) conj
    rw [map_mul, map_mul, modN_reduction_map_idempotent, modN_reduction_map_idempotent, table] at this
    exact ((hr.map (zmod_matrix_ring_hom κ N)).mul_right_cancel this).symm
  have h_tau_7 : f'ᵀ * E' * f' = E := by
    refine modular_ring_type.exp_map_injective (hr.mul_right_cancel
      (((isUnit_transpose r).2 hr).mul_left_cancel ?_))
    have h1 : rᵀ * ((f'ᵀ * E' * f').map (↑) * r) =
        (f'.map (↑) * r)ᵀ * E'.map ((↑) : ℤ → modular_ring_type) * (f'.map (↑) * r) := by
      simp only [int_matrix_map_mul_matrix_quadratic_forms_4, transpose_mul, transpose_map, mul_assoc]
    have h2 : (r' * f.map (↑))ᵀ * E'.map ((↑) : ℤ → modular_ring_type) * (r' * f.map (↑)) =
        (f.map (↑))ᵀ * (r'ᵀ * E'.map (↑) * r') * f.map (↑) := by
      simp only [transpose_mul, mul_assoc]
    rw [h1, ← conj, h2, inv', ← mul_assoc, inv, ← keep]
    simp only [int_matrix_map_mul_matrix_quadratic_forms_4, transpose_map, mul_smul_comm, smul_mul_assoc]
  have back : hᵀ * E * h = E' := by
    calc hᵀ * E * h = (f * h)ᵀ * E' * (f * h) := by simp only [← keep, transpose_mul, mul_assoc]
      _ = E' := by rw [hf', transpose_one, one_mul, mul_one]
  have one : h * f' = 1 := hE.em_equals_one_below_neg_R k₀ (centralizer_membership_iff.1 ((restrict_to_left_component.mem_inv_x hf').mul h_conj_witness_2))
    (by calc (h * f')ᵀ * E * (h * f') = f'ᵀ * (hᵀ * E * h) * f' := by
                simp only [transpose_mul, mul_assoc]
          _ = E := by rw [back, h_tau_7])
    hN (by rw [int_matrix_map_mul_matrix_quadratic_forms_4, mod, int_matrix_inverse_map_cast _ hf])
  rw [← one_mul f', ← hf', mul_assoc, one, mul_one]

def sign_type_from_embedding {G : Type} [Group G] (ρ : G →* Matrix κ κ modular_ring_type) (N : ℕ+) (hab : a * b = 1) :
    G →* Matrix κ κ (ZMod N) where
  toFun s := a.map (↑) * zmod_matrix_ring_hom κ N (ρ s) * b.map (↑)
  map_one' := by rw [map_one, map_one, mul_one, int_matrix_inverse_map_cast _ hab]
  map_mul' s t := by
    have := int_matrix_inverse_map_cast (ZMod N) (mul_eq_one_comm.1 hab)
    rw [map_mul, map_mul]
    calc _ = a.map (↑) * zmod_matrix_ring_hom κ N (ρ s) * (b.map (↑) * a.map (↑)) *
            zmod_matrix_ring_hom κ N (ρ t) * b.map (↑) := by
          rw [this, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

theorem conjugate_modN_trivial_element {G : Type} [Group G] {ρ : G →* Matrix κ κ modular_ring_type} {N : ℕ+} (hab : a * b = 1)
    {s : G}
    (hs : (ρ s).map (· N) = 1) : sign_type_from_embedding ρ N hab s = 1 := by
  change a.map (↑) * (ρ s).map (· N) * b.map (↑) = 1
  rw [hs, mul_one, int_matrix_inverse_map_cast _ hab]

theorem equal_conjugate_modN_implies_intertwining {G : Type} [Group G] {ρ ρ' : G →* Matrix κ κ modular_ring_type} {N : ℕ+}
    (hab : a * b = 1) (hab' : a' * b' = 1) (h : sign_type_from_embedding ρ N hab = sign_type_from_embedding ρ' N hab') (s : G) :
    zmod_matrix_ring_hom κ N (ρ' s) * (b' * a).map (↑) = (b' * a).map (↑) * zmod_matrix_ring_hom κ N (ρ s) := by
  have h0 : a.map (↑) * zmod_matrix_ring_hom κ N (ρ s) * b.map (↑) =
      a'.map (↑) * zmod_matrix_ring_hom κ N (ρ' s) * b'.map
    (↑) :=
    DFunLike.congr_fun h s
  have h1 := int_matrix_inverse_map_cast (ZMod N) (mul_eq_one_comm.1 hab)
  have h2 := int_matrix_inverse_map_cast (ZMod N) (mul_eq_one_comm.1 hab')
  rw [int_matrix_map_mul_matrix_quadratic_forms_4]
  calc _ = b'.map (↑) * (a'.map (↑) * zmod_matrix_ring_hom κ N (ρ' s) * b'.map (↑)) * a.map (↑) := by
        simp only [← mul_assoc, h2, one_mul]
    _ = _ := by rw [← h0]; simp only [mul_assoc, h1, mul_one]

end height_bounds_and_polynomial_evaluation

theorem abelian_var_structure.galois_law_modN_trivial {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g : ℕ}
    (F : abelian_var_structure A e g)
    {w : height_one_spectrum_of_ring_of_integers K} (E : prime_above_structure w) (good : torsion_fixed_by_automorphism A w) {N : ℕ+}
      (hN : (N : ℕ) < E.p) {s : intermediate_field_degree_as_set_function K} (hs : padic_power_compatibility E.e 1 s.1) :
    (F.law s).map (· N) = 1 := by
  have hw : ¬ rational_integer_in_ideal w (N : ℕ) := fun h => by
    have := (E.above _).1 h
    have e1 : E.e ((((N : ℕ) : ℤ) : NumberField.RingOfIntegers K) : K) =
      (((N : ℕ) : ℚ_[E.p]) : PadicAlgCl E.p) := by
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

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open Matrix lattice_embedding_norm_bounds RealInnerProductSpace

variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] [Fintype G] [DecidableEq G]
    {j : Matrix κ κ ℝ}
  {α : G →* RingAut (integer_centralizer_subring j)} {E : G → Matrix κ κ ℤ} {k : ℕ}

omit [Fintype κ] [DecidableEq κ] in
private theorem smul_left_cancel_nnreal {X Y : Matrix κ κ ℤ} (k₀ : k ≠ 0) (e : k • X = k • Y) : X = Y :=
  Matrix.ext fun i l => nsmul_right_injective k₀ (congrFun (congrFun e i) l)

private theorem relation_descend {E X Y : Matrix κ κ ℤ} (h : polarization_condition_matrix_quadratic_forms_2 j E k) (k₀ : k ≠ 0)
    (e : E * X = E * Y) : X = Y := by
  obtain ⟨E', hE⟩ := h.exponent
  have c := congrArg (E' * ·) e
  simp only [← mul_assoc, hE, smul_mul_assoc, one_mul] at c
  exact smul_left_cancel_nnreal k₀ c

private theorem right_inverse_of_left_inverse_full {E E' : Matrix κ κ ℤ} (h : polarization_condition_matrix_quadratic_forms_2 j E k) (k₀ : k ≠ 0)
    (hE : E' * E = k • 1) :
    E * E' = k • 1 := by
  refine transpose_injective (relation_descend h k₀ (neg_injective ?_))
  rw [← neg_mul, ← neg_mul, ← h.alternating, ← transpose_mul, ← transpose_mul, mul_assoc, hE,
    mul_smul_comm,
    smul_mul_assoc, mul_one, one_mul]

private theorem transpose_map_commute {a : Matrix κ κ ℤ} (ha : a ∈ integer_centralizer_subring j) (E : Matrix κ κ ℤ) :
    jᵀ * (aᵀ * E).map ((↑) : ℤ → ℝ) = (a.map ((↑) : ℤ → ℝ))ᵀ * (jᵀ * E.map (↑)) := by
  rw [← mul_assoc, ← transpose_mul, ← centralizer_membership_iff.2 ha, transpose_mul, mul_assoc]
  exact congrArg (jᵀ * ·) (Matrix.map_mul (f := Int.castRingHom ℝ))

variable (E) in
def adjoint_pair_relation (A B : Matrix G G (integer_centralizer_subring j)) : Prop :=
  ∀ s u, E u * B u s = (A s u : Matrix κ κ ℤ)ᵀ * E s

variable (α E) in
def equivariant_adjoint_subring : Subring (Matrix G G (integer_centralizer_subring j)) where
  carrier := {A | (∀ γ s u, A (γ * s) (γ * u) = α γ (A s u)) ∧ ∃ B, adjoint_pair_relation E A B}
  mul_mem' := by
    rintro A A' ⟨h, B, hB⟩ ⟨h', B', hB'⟩
    refine ⟨fun γ s u => ?_, B' * B, fun s u => ?_⟩
    · rw [mul_apply, mul_apply, map_sum, ← Equiv.sum_comp (Equiv.mulLeft γ)]
      simp [h, h']
    · simp only [mul_apply, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, transpose_sum,
        Finset.mul_sum,
        Finset.sum_mul, transpose_mul]
      exact Finset.sum_congr rfl fun v _ => by rw [← mul_assoc, hB', mul_assoc, hB, mul_assoc]
  one_mem' := ⟨fun γ s u => by simp [one_apply, apply_ite (α γ)], 1, fun s u => by
    rcases eq_or_ne s u with rfl | h
    · simp
    · simp [h, h.symm]⟩
  add_mem' := by
    rintro A A' ⟨h, B, hB⟩ ⟨h', B', hB'⟩
    exact ⟨fun γ s u => by
      simp [h, h'], B + B', fun s u => by simp [mul_add, add_mul, hB s u, hB' s u]⟩
  zero_mem' := ⟨by simp, 0, fun s u => by simp⟩
  neg_mem' := by
    rintro A ⟨h, B, hB⟩
    exact ⟨fun γ s u => by simp [h], -B, fun s u => by simp [hB s u]⟩

theorem equivariant_additive_hom_exists (hE : ∀ s, polarization_condition_matrix_quadratic_forms_2 j (E s) k) (k₀ : k ≠ 0) :
    ∃ L : (G → integer_centralizer_subring j) →+ equivariant_adjoint_subring α E, ∀ y s u, (L y).1 s u = k • α s (y (s⁻¹ * u)) := by
  choose E' h_k_exists using fun s => (hE s).exponent
  have e : ∀ s u (a : integer_centralizer_subring j), E u * (E' u * a.1ᵀ * E s) = (k • a).1ᵀ * E s := fun s u a => by
    rw [← mul_assoc, ← mul_assoc, right_inverse_of_left_inverse_full (hE u) k₀ (h_k_exists u), smul_mul_assoc, one_mul]
    rfl
  refine ⟨.mk' (fun y => ⟨of fun s u => k • α s (y (s⁻¹ * u)), fun γ s u => by simp [mul_assoc],
    of fun u s => ⟨_, (hE u).adjoint_membership_transfer (hE s) (k • α s (y (s⁻¹ * u))).2 (e s u _)⟩, fun s u =>
      e s u _⟩)
    fun y y' => Subtype.ext (Matrix.ext fun s u => ?_), fun _ _ _ => rfl⟩
  simp

omit [Group G] [DecidableEq κ] in
private theorem diagonal_posdef_comp {P : G → Matrix κ κ ℝ} (h : ∀ s, (P s).PosDef) :
    (comp G G κ κ ℝ (diagonal P)).PosDef := by
  refine .of_dotProduct_mulVec_pos (Matrix.ext fun ⟨s, i⟩ ⟨u, l⟩ => ?_) fun x hx => ?_
  · rcases eq_or_ne s u with rfl | c
    · simpa using (h s).1.apply i l
    · simp [c, c.symm]
  obtain ⟨⟨s, i⟩, hi⟩ := Function.ne_iff.1 hx
  refine (Finset.sum_pos' (fun u _ => (h u).posSemidef.dotProduct_mulVec_nonneg fun l => x (u, l))
    ⟨s, Finset.mem_univ s, (h s).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨i, hi⟩)⟩).trans_eq ?_
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, star_trivial]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => congrArg _ ?_
  rw [Finset.sum_eq_single u (fun v _ c => by simp [c.symm]) (by simp)]
  simp

theorem zmodq_module_extension (hE : ∀ s, polarization_condition_matrix_quadratic_forms_2 j (E s) k) (k₀ : k ≠ 0)
    (tr : ∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace)
    (move : ∀ γ s u (a b : integer_centralizer_subring j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
      E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) :
    ∃ F : ring_module_structure (equivariant_adjoint_subring α E) (EuclideanSpace ℝ ((G × κ) × G × κ)),
      (∀ A, adjoint_pair_relation E A.1 (F.adjoint A).1) ∧
      ∀ A C, ⟪F.embed A, F.embed (F.adjoint C)⟫ =
        (Fintype.card G * ∑ u, (A.1 1 u * C.1 u 1 : Matrix κ κ ℤ).trace : ℤ) := by
  choose B hB using fun A : equivariant_adjoint_subring α E => A.2.2
  have back : ∀ A, adjoint_pair_relation E (B A) A.1 := fun A u s => neg_injective <| by
    rw [← neg_mul, ← mul_neg, ← (hE s).alternating, ← (hE u).alternating, ← transpose_mul, hB,
      transpose_mul,
      transpose_transpose]
  have mem : ∀ A, B A ∈ equivariant_adjoint_subring α E :=
    fun A => ⟨fun γ u s => Subtype.ext <| relation_descend (hE (γ * u)) k₀ <| by
    rw [hB, A.2.1, move γ s u _ _ (hB A s u)], _, back A⟩
  let r : equivariant_adjoint_subring α E →+* Matrix (G × κ) (G × κ) ℤ :=
    (compRingEquiv G κ ℤ).toRingHom.comp ((integer_centralizer_subring j).subtype.mapMatrix.comp (equivariant_adjoint_subring α E).subtype)
  obtain ⟨F, adjoint, inner⟩ := positive_definite_adjoint_embedding r
    (fun A A' e => Subtype.ext (Matrix.ext fun s u => Subtype.ext (Matrix.ext fun i l =>
      congrFun (congrFun e (s, i)) (u, l))))
    (diagonal_posdef_comp fun s => (hE s).positive) (fun A => ⟨B A, mem A⟩) fun A => by
      refine ((compRingEquiv G κ ℝ).map_mul _ (of fun u s => (B A u s).1.map (↑))).symm.trans
        (Eq.trans (congrArg _ (Matrix.ext fun u s => ?_))
          ((compRingEquiv G κ ℝ).map_mul (of fun u s => ((A.1 s u).1.map (↑))ᵀ) _))
      rw [diagonal_mul, mul_diagonal, of_apply, of_apply, ← transpose_map_commute (A.1 s u).2, ← hB,
        mul_assoc]
      exact congrArg (jᵀ * ·) (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  refine ⟨F, fun A => adjoint ▸ hB A, fun A C => ?_⟩
  have LT_no_boundary_negative_pair : (⟨B ⟨B C, mem C⟩, mem _⟩ : equivariant_adjoint_subring α E) = C :=
    Subtype.ext (Matrix.ext fun u s =>
      Subtype.ext (relation_descend (hE u) k₀ ((hB _ s u).trans (back C s u).symm)))
  rw [inner, adjoint, LT_no_boundary_negative_pair, ← map_mul, trace, Fintype.sum_prod_type, Int.cast_inj]
  have diagonal :
    ∀ s, ((A * C).1 s s : Matrix κ κ ℤ).trace = ((A * C).1 1 1 : Matrix κ κ ℤ).trace := fun s => by
    rw [← tr s ((A * C).1 1 1), ← (A * C).2.1, mul_one]
  refine (Finset.sum_congr rfl fun s _ => diagonal s).trans ?_
  simp [mul_apply, trace_sum]

theorem exists_map_global {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : ring_module_structure (equivariant_adjoint_subring α E) V}
    (inner : ∀ A C, ⟪F.embed A, F.embed (F.adjoint C)⟫ =
      (Fintype.card G * ∑ u, (A.1 1 u * C.1 u 1 : Matrix κ κ ℤ).trace : ℤ))
    {L : (G → integer_centralizer_subring j) →+ equivariant_adjoint_subring α E} (hL : ∀ y s u, (L y).1 s u = k • α s (y (s⁻¹ * u)))
      (dual : trace_pairing_representative j k)
    (φ : equivariant_adjoint_subring α E →+ ℤ) :
      ∃ C, ∀ A, ⟪F.embed A, F.embed C⟫ = (Fintype.card G * k * k * k : ℕ) * φ A := by
  choose b hb using fun u => dual ((φ.comp L).comp (AddMonoidHom.single (fun _ => integer_centralizer_subring j) u))
  refine ⟨F.adjoint (L fun v => α v (b v⁻¹)), fun A => ?_⟩
  have row : L (A.1 1) = k • A := Subtype.ext (Matrix.ext fun s u => by
    rw [hL, ← A.2.1, mul_one, mul_inv_cancel_left]
    rfl)
  have one : ∀ u, (A.1 1 u * (L fun v => α v (b v⁻¹)).1 u 1 : Matrix κ κ ℤ).trace =
      k * (k * φ (L (Pi.single u (A.1 1 u)))) := fun u => by
    rw [hL, mul_one, inv_inv, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      RingAut.one_apply,
      AddSubmonoidClass.coe_nsmul, mul_smul_comm, trace_smul, hb, nsmul_eq_mul]
    rfl
  rw [inner, Finset.sum_congr rfl fun u _ => one u, ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum,
    ← map_sum,
    Finset.univ_sum_single, row, map_nsmul, nsmul_eq_mul]
  push_cast
  ring

theorem matrix_identity_from_sums (hE : ∀ s, polarization_condition_matrix_quadratic_forms_2 j (E s) k) (k₀ : k ≠ 0) {r m : ℕ}
    {x y : Fin r → equivariant_adjoint_subring α E} {w ε : equivariant_adjoint_subring α E} (hε : ∀ s u, ε.1 s u = k • 1)
    (hy : ∀ i, adjoint_pair_relation E (x i).1 (y i).1) (hx : ∀ i, x i * ε = (Fintype.card G * k) • x i)
    (hw : w * ∑ i, y i * x i = m • ε) : ∃ X : Matrix κ κ ℤ,
      X * ∑ i, ∑ s, (α s ((x i).1 1 1) : Matrix κ κ ℤ)ᵀ * E s * α s ((x i).1 1 1) =
        (m * k * k) • 1 := by
  have const : ∀ i s u, (x i).1 s u = α s ((x i).1 1 1) := fun i s u => by
    have e : ∀ u, ∑ v, k • (x i).1 s v = (Fintype.card G * k) • (x i).1 s u := fun u => by
      refine Eq.trans (Finset.sum_congr rfl fun v _ =>
        ?_) (congrFun (congrFun (congrArg Subtype.val (hx i)) s) u)
      change _ = (x i).1 s v * ε.1 v u
      rw [hε, mul_smul_comm, mul_one]
    rw [← (x i).2.1, mul_one]
    exact Subtype.ext (smul_left_cancel_nnreal (mul_ne_zero Fintype.card_ne_zero k₀)
      (congrArg Subtype.val ((e u).symm.trans (e s))))
  generalize hS : ∑ i, ∑ s, (α s ((x i).1 1 1) : Matrix κ κ ℤ)ᵀ * E s * α s ((x i).1 1 1) = S
  choose E' h_k_exists using fun s => (hE s).exponent
  have extract_first_column : ∀ u, E u * (∑ i, y i * x i).1 u 1 = S := fun u => by
    simp only [← hS, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, Matrix.sum_apply, mul_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by
      rw [← mul_assoc, hy, const i s u, const i s 1]
  generalize ∑ i, y i * x i = h at hw extract_first_column
  have e : ∑ u, (w.1 1 u).1 * (h.1 u 1).1 = m • k • (1 : Matrix κ κ ℤ) := by
    have e := congrArg (fun A : equivariant_adjoint_subring α E => (A.1 1 1).1) hw
    simpa only [Subring.coe_mul, mul_apply, AddSubmonoidClass.coe_finsetSum,
      AddSubmonoidClass.coe_nsmul,
      Matrix.smul_apply, hε, OneMemClass.coe_one] using e
  refine ⟨∑ u, w.1 1 u * E' u, ?_⟩
  rw [Finset.sum_mul, mul_comm, mul_smul, mul_smul, ← e, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ => by
    rw [← extract_first_column u, mul_assoc, ← mul_assoc (E' u), h_k_exists, smul_mul_assoc, one_mul, mul_smul_comm]

omit [DecidableEq G] in
theorem full_matrix_from_sum_factorial (hE : ∀ s, polarization_condition_matrix_quadratic_forms_2 j (E s) k) {r m : ℕ} (m₀ : 0 < m)
    {y : Fin r → G → integer_centralizer_subring j} {X : Matrix κ κ ℤ}
    (key : X * ∑ i, ∑ s, (y i s : Matrix κ κ ℤ)ᵀ * E s * y i s = m • 1) :
    polarization_condition_matrix_quadratic_forms_2 j (∑ i, ∑ s, (y i s : Matrix κ κ ℤ)ᵀ * E s * y i s) m.factorial := by
  refine ⟨?_, (PosSemidef.posDef_iff_det_ne_zero ?_).2 ?_, ?_⟩
  · simp [transpose_sum, (hE _).alternating, mul_assoc]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    simp only [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun i _ => posSemidef_sum _ fun s _ => ?_
    rw [map_mul, ← mul_assoc, show jᵀ * (Int.castRingHom ℝ).mapMatrix _ = _ from transpose_map_commute
      (y i s).2 _]
    exact (hE s).positive.posSemidef.conjTranspose_mul_mul_same _
  · rw [det_mul]
    refine mul_ne_zero (left_ne_zero_of_mul ((det_mul jᵀ _).symm.trans_ne
      (hE 1).positive.det_pos.ne')) ?_
    rw [← Int.cast_det, Int.cast_ne_zero]
    refine right_ne_zero_of_mul (a := X.det) ?_
    rw [← det_mul, key, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one]
    positivity
  · obtain ⟨q, hq⟩ := Nat.dvd_factorial m₀ le_rfl
    exact ⟨q • X, by rw [smul_mul_assoc, key, smul_smul, mul_comm, ← hq]⟩

def bounding_function_t_matrix_quadratic_forms_4 (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * aux_total_bound_b (t * t * (t * t)) +
    (t * t * (t * t) + t * t.factorial)

private theorem bounding_function_computability : Computable bounding_function_t_matrix_quadratic_forms_4 :=
  have hf : Computable fun t : ℕ => t.factorial := computable_function_closure_alt.computable_factorial_computable_function_closure_alt .id
  have h4 : Computable fun t : ℕ => t * t * (t * t) :=
    computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt .id .id)
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt .id .id)
  have hc : Computable fun t : ℕ => aux_total_bound_b (t * t * (t * t)) :=
    computable_auxiliary_function.comp h4
  computable_function_closure_alt.computable_add_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt .id hf) hf) hf) hc) (computable_function_closure_alt.computable_add_computable_function_closure_alt h4
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt .id hf))

theorem group_action_matrix_integer_sum_existence : computable_reduction_statement := by
  have hf : Computable fun t : ℕ => t.factorial := computable_function_closure_alt.computable_factorial_computable_function_closure_alt .id
  have hs : Computable fun t : ℕ => aux_t_expression_b_lattice_embedding_norm_bounds (bounding_function_t_matrix_quadratic_forms_4 t) :=
    computable_factorial_bound_lattice_embedding_norm_bounds.comp bounding_function_computability
  refine ⟨_, computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt
    (computable_function_closure_alt.computable_factorial_computable_function_closure_alt hs) hf) hf, fun κ G _ _ _ _ j α E t hκ hG dual hE tr move =>
    ?_⟩
  classical
  have k₀ := t.factorial_ne_zero
  have G₀ : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  obtain ⟨L, hL⟩ := equivariant_additive_hom_exists (α := α) hE k₀
  obtain ⟨F, adjoint, inner⟩ := zmodq_module_extension hE k₀ tr move
  have dim : Module.finrank ℝ (EuclideanSpace ℝ ((G × κ) × G × κ)) ≤ t * t * (t * t) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod]
    gcongr
  have modular_form_existence_from_growth : F.modular_form_existence_property (bounding_function_t_matrix_quadratic_forms_4 t) := fun A => by
    obtain ⟨n, n₀, hn⟩ := torsion_via_dual_pairing dim ring_module_structure.integral_embedding_implies (by
      positivity) (exists_map_global inner hL dual) A
    refine ⟨n, n₀, AddSubgroup.closure_mono (fun b hb => ?_) hn⟩
    refine LE.le.trans (α := ℝ) hb (Nat.cast_le.2 (le_add_right ?_))
    gcongr
  have hε : ∀ s u, (L 1).1 s u = t.factorial • 1 := fun s u => by rw [hL, Pi.one_apply, map_one]
  obtain ⟨r, x, w, hx, hw⟩ :=
    modular_form_existence_from_growth.scaled_idempotent_factorial_bound (dim.trans (le_add_left le_self_add))
    (mul_ne_zero G₀ k₀) (le_add_left (le_add_left (Nat.mul_le_mul_right _ hG))) (e := L 1)
    (Subtype.ext (Matrix.ext fun s u => by
      rw [Subring.coe_mul, mul_apply, AddSubmonoidClass.coe_nsmul, Matrix.smul_apply]
      simp [hε, mul_assoc]))
  obtain ⟨X, key⟩ := matrix_identity_from_sums hE k₀ hε (fun i => adjoint (x i)) hx hw
  exact ⟨r, fun i => (x i).1 1 1, full_matrix_from_sum_factorial hE (by positivity) key⟩

end matrix_quadratic_forms

end
