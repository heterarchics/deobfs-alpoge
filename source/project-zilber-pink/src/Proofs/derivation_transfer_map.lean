import Proofs.galois_integral_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.etale_lifting
open Matrix almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism
open evaluation_subspace (subspace_data_structure lie_subalgebra_carrier_condition matroid_isomorphism differential_matrix_data submodule_extension_structure ad_equivariance diag_weight_shift block_extract_lower_right jacobian_criterion_2)
section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {N n : ℕ} (ψ : B →+* B')
theorem map_sum_smul_commutes {ι : Type} [Fintype ι] (x : ι → B) (c : ι → sq_matrix N B) : (∑ i, x i • c i).map ψ = ∑ i, ψ (x i) • (c i).map ψ := by
  ext a b; simp [Matrix.sum_apply]
theorem map_ad_map (L : structure_alt_jac N) (x : vec_2 N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext a b; simp [ad, Matrix.sum_apply]
theorem ring_hom_map_matVec_mul (g : sq_matrix N B) (x : vec_2 N B) : ψ ∘ (g *ᵥ x) = g.map ψ *ᵥ (ψ ∘ x) := funext fun i => ψ.map_mulVec g x i
theorem sum_smul_linearity {ι : Type} [Fintype ι] (c : Fin N → sq_matrix N B) (z : ι → B) (x : ι → vec_2 N B) :
    ad_equivariance c (∑ j, z j • x j) = ∑ j, z j • ad_equivariance c (x j) := by
  simp only [ad_equivariance, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, Finset.smul_sum, smul_assoc]
  exact Finset.sum_comm
theorem map_congruence {c c' : Fin N → sq_matrix N B} {g : sq_matrix N B} (h : ∀ x, g * ad_equivariance c x = ad_equivariance c' (g *ᵥ x) * g) (x : vec_2 N B') :
    g.map ψ * ad_equivariance (fun i => (c i).map ψ) x = ad_equivariance (fun i => (c' i).map ψ) (g.map ψ *ᵥ x) * g.map ψ := by
  rw [show x = ∑ j, x j • ψ ∘ Pi.single j 1 by ext i; simp [Pi.single_apply, apply_ite ψ], mulVec_sum]
  simp only [mulVec_smul, sum_smul_linearity, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← ring_hom_map_matVec_mul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := congrArg (·.map ψ) (h (Pi.single j 1))
  simp only [Matrix.map_mul, ad_equivariance, map_sum_smul_commutes] at this
  exact this
theorem slice_u (d : Derivation ℤ B' B') : good_structure_bundle ψ (d.toLinearMap.toAddMonoidHom.comp ψ.toAddMonoidHom) := fun a b =>
  (congrArg d (map_mul ψ a b)).trans ((d.leibniz _ _).trans (congrArg _ (mul_comm _ _)))
theorem brumerkraemer_bound [IsDomain B] [CharZero B] (d : Derivation ℤ B B) {r : B} (h : IsAlgebraic ℤ r) : d r = 0 := by
  obtain ⟨f, z, e⟩ := h
  induction k : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ m ih =>
  have o : f.natDegree ≠ 0 := fun o => z (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero o] at e ⊢
    rw [show f.coeff 0 = 0 by simpa using e, map_zero])
  have := d.comp_aeval_eq r f
  rw [e, map_zero, smul_eq_mul, zero_eq_mul] at this
  exact this.elim (fun w => ih _ (k ▸ Polynomial.natDegree_derivative_lt o) _
    (mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero o) w rfl) id
variable {s : CoefficientData} {P : subspace_data_structure A s.N n} {φ : A →+* B} {g : sq_matrix s.N B}
include ψ in
theorem transfer_residue_etale_existence (h : submodule_extension_structure s B) : submodule_extension_structure s B' := ⟨map_ofNat ψ 2 ▸ h.1.map ψ, by
  rw [show transpose_relation s.L B' = ψ.mapMatrix (transpose_relation s.L B) from Matrix.ext fun _ _ => (map_intCast ψ _).symm, ← RingHom.map_det]
  exact h.2.map ψ⟩
theorem map_transfer_residue_etale_existence_2 (h : lie_subalgebra_carrier_condition P φ g) : lie_subalgebra_carrier_condition P (ψ.comp φ) (g.map ψ) := by
  refine ⟨h.1.map ψ.mapMatrix, fun x => (map_congruence ψ h.2.1 x).trans (congrArg (fun c => ad_equivariance c _ * _) (funext fun i =>
    Matrix.ext fun _ _ => map_intCast ψ _)), ?_⟩
  have := congrArg (·.map ψ) h.2.2
  simp only [Matrix.map_mul, subspace_data_structure.ad, ad_equivariance, map_sum_smul_commutes, diag_weight_shift, diagonal_map (map_zero ψ), map_sub, map_natCast, map_one] at this
  exact this
theorem solution_map_along_ring_hom {𝒬} (h : matroid_isomorphism P 𝒬 φ g) : matroid_isomorphism P 𝒬 (ψ.comp φ) (g.map ψ) := ⟨map_transfer_residue_etale_existence_2 ψ h.1, fun Q m => by
  rw [← MvPolynomial.map_map, ← h.2 Q m, block_extract_lower_right, block_extract_lower_right, MvPolynomial.eval₂_comp_left]
  exact congrArg₂ (MvPolynomial.eval₂ · · Q) (RingHom.ext_int _ _) (funext fun i => by simp [mulVec, dotProduct])⟩
theorem prod_X_sub_C (de : ring_homomorphism_transfer) (e : good_homomorphism_data P.t) (o : P.base_change_data) (d : Derivation ℤ B B) : P.has_relatively_compact_range φ d :=
  ((de _ _ _ e).2 P.d fun i j => (o.dt i j).1).2 _ φ _ (slice_u φ d)
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {l N p M : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} {v : transcendental_witness p} {R : Type} [CommRing R]
  (δ : W.quaternion_structure v M R)
structure cartan_matrix_condition (d : Fin s.m → Derivation ℤ R R) (a : Fin s.m → vec_2 s.N R) : Prop where
  du : dual_basis_pair_for_submodule d (δ.φ ∘ (W.P δ.j).t) ∧ ∀ i j r, d i (d j r) = d j (d i r)
  ch : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e, good_structure_bundle ψ e → (∀ r, e r = ∑ j, e (δ.φ ((W.P δ.j).t j)) * ψ (d j r)) ∧
    δ.g.map e + δ.g.map ψ * ∑ j, e (δ.φ ((W.P δ.j).t j)) • ((W.P δ.j).Γ j).map (ψ.comp δ.φ) =
      ad s.L B (∑ j, e (δ.φ ((W.P δ.j).t j)) • ψ ∘ a j) * δ.g.map ψ
  cn : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e b, differential_matrix_data (W.P δ.j) (ψ.comp δ.φ) (δ.g.map ψ) e b ↔
    b = ∑ j, e (ψ (δ.φ ((W.P δ.j).t j))) • ψ ∘ a j
theorem lift_to_extended_index (de : ring_homomorphism_transfer) (co : jacobian_criterion_2) (A : W.main_axioms_valuation_subring_equivalence H N) : ∃ d a, cartan_matrix_condition δ d a := by
  obtain ⟨e, o, u, -⟩ := A.etale_and_subring δ.j
  obtain ⟨⟨d, h⟩, k⟩ := de _ _ _ δ.to_onnf_abbrev.1
  choose a ha _ using fun j => (co s _ _ _ δ.φ o (transfer_residue_etale_existence δ.φ u) _ δ.iso.1).1 (d j) (prod_X_sub_C de e o (d j))
  have ch : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e, good_structure_bundle ψ e → δ.g.map e + δ.g.map ψ * ∑ j, e (δ.φ ((W.P δ.j).t j)) •
      ((W.P δ.j).Γ j).map (ψ.comp δ.φ) = ad s.L B (∑ j, e (δ.φ ((W.P δ.j).t j)) • ψ ∘ a j) * δ.g.map ψ := fun ψ e b => by
    rw [show δ.g.map e = ∑ j, e (δ.φ ((W.P δ.j).t j)) • (δ.g.map (d j)).map ψ from Matrix.ext fun x y =>
      ((Matrix.sum_apply _ _ _ _).trans ((k d h).2 _ ψ e b _).symm).symm]
    refine Eq.trans ?_ (congrArg (· * δ.g.map ψ) (sum_smul_linearity (fun i => (s.L.c i).map Int.cast) _ fun j => ψ ∘ a j).symm)
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (·.map ψ) (ha j).2
    simp only [subspace_data_structure.derivation_image, show ∀ i, d j (δ.φ _) = _ from h j, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Matrix.map_mul, Matrix.map_add _ (map_add ψ), map_ad_map] at this
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact congrArg _ this
  exact ⟨d, a, ⟨h, (k d h).1⟩, fun ψ e b => ⟨(k d h).2 _ ψ e b, ch ψ e b⟩, fun ψ e' b =>
    have c : differential_matrix_data (W.P δ.j) (ψ.comp δ.φ) (δ.g.map ψ) e' (∑ j, e' (ψ (δ.φ ((W.P δ.j).t j))) • ψ ∘ a j) := ⟨prod_X_sub_C de e o e', ch ψ _ (slice_u ψ e')⟩
    ⟨fun w => ((co s _ _ _ (ψ.comp δ.φ) o (transfer_residue_etale_existence (ψ.comp δ.φ) u) _ (map_transfer_residue_etale_existence_2 ψ δ.iso.1)).1 e' c.1).unique w c, fun w => w ▸ c⟩⟩
variable {δ} {d : Fin s.m → Derivation ℤ R R} {a₀ : Fin s.m → vec_2 s.N R}
theorem cartan_matrix_condition.over_preserves_membership [Fact p.Prime] (b : cartan_matrix_condition δ d a₀) {a : refined_local_solution_data v C s M} {ι : R →+* a.R} (h : compatibility_condition_extension_data_boundedness a δ ι) (i : Fin s.m) :
    a.A i = ι ∘ a₀ i ∧ ∀ r, a.d i (ι r) = ι (d i r) := by
  have e : ∀ j, a.d i (ι (δ.φ ((W.P δ.j).t j))) = if i = j then 1 else 0 := fun j => (h.t j).1 ▸ a.dt i j
  exact ⟨((b.cn ι _ _).1 (h.t i).2).trans (by simp only [e]; simp), fun r => ((b.ch ι _ (slice_u ι (a.d i))).1 r).trans
    ((Finset.sum_congr rfl fun j _ => congrArg (· * _) (e j)).trans (by simp))⟩
theorem quaternion_structure.etale_and_subring (int_weight_to_lie : noetherian_etale_regular_tuple_property) (A : W.main_axioms_valuation_subring_equivalence H N) (δ : W.quaternion_structure v M R) : δ.φ.Etale ∧ δ.lam.Etale ∧
    good_homomorphism_data (Subring.inclusion δ.left_right_mul.le ∘ (W.P δ.j).t) :=
  have k := (int_weight_to_lie _ _ _ (A.etale_and_subring δ.j).1).2.2.2.1
  have e := (k _ _).1.2 δ.left_right_mul.etale_and_subring
  ⟨(k _ _).1.1 δ.to_onnf_abbrev.1, ((int_weight_to_lie _ _ _ e).2.2.2.1 _ _).1.1 δ.to_onnf_abbrev.1, e⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism.etale_lifting
