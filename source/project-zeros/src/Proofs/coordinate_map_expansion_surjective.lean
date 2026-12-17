module
public import Proofs.basis_repr_zmod_quotient

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.coord_map_quotient
open entropy_decomposition_determinant additive_combinatorics_sieve.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem coord_map_expansion {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* algebraic_closure_zmod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : vec_mod_q D N) :
    ι (lift_vec_to_O b x) = ∑ c, ZMod.castHom hPN (algebraic_closure_zmod P) (x c) * ι (b c) := by
  simp only [lift_vec_to_O, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [zsmul_eq_mul, ZMod.castHom_apply, Int.cast_natCast, ZMod.natCast_val]

theorem coord_map_additive {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* algebraic_closure_zmod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x y : vec_mod_q D N) :
    ι (lift_vec_to_O b (x + y)) = ι (lift_vec_to_O b x) + ι (lift_vec_to_O b y) := by
  rw [coord_map_expansion b ι hPN, coord_map_expansion b ι hPN, coord_map_expansion b ι hPN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Pi.add_apply, map_add, add_mul]

theorem coord_map_scalar_shift {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* algebraic_closure_zmod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : vec_mod_q D N) (t : O) :
    ι (lift_vec_to_O b (add_basis_repr_to_zmod b x t)) = ι (lift_vec_to_O b x) + ι t := by
  rw [add_basis_repr_to_zmod, coord_map_additive b ι hPN]
  congr 1
  rw [coord_map_expansion b ι hPN]
  conv_rhs => rw [← b.sum_repr t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [basis_repr_to_zmod, map_intCast, map_zsmul, zsmul_eq_mul, map_mul]

theorem coord_map_surjective {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* algebraic_closure_zmod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    Function.Surjective fun x : vec_mod_q D N => Ideal.Quotient.mk (RingHom.ker ι) (lift_vec_to_O b x) := by
  intro a
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨add_basis_repr_to_zmod b 0 t, ?_⟩
  show Ideal.Quotient.mk _ (lift_vec_to_O b (add_basis_repr_to_zmod b 0 t)) = Ideal.Quotient.mk _ t
  rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, coord_map_scalar_shift b ι hPN, sub_eq_zero]
  simp [lift_vec_to_O]

theorem coord_map_finite_decomposition {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* algebraic_closure_zmod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    ∃ (R : Type) (_ : Fintype R) (e : vec_mod_q D N ≃ (O ⧸ RingHom.ker ι) × R),
      ∀ x, (e x).1 = Ideal.Quotient.mk (RingHom.ker ι) (lift_vec_to_O b x) := by
  classical
  let f : vec_mod_q D N →+ O ⧸ RingHom.ker ι :=
    { toFun := fun x => Ideal.Quotient.mk (RingHom.ker ι) (lift_vec_to_O b x)
      map_zero' := by simp [lift_vec_to_O]
      map_add' := fun x y => by
        show Ideal.Quotient.mk _ (lift_vec_to_O b (x + y)) = Ideal.Quotient.mk _ (lift_vec_to_O b x) + Ideal.Quotient.mk _ (lift_vec_to_O b y)
        rw [← RingHom.map_add, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, map_add,
          coord_map_additive b ι hPN, sub_self] }
  have hf : Function.Surjective f := coord_map_surjective b ι hPN
  have hs : ∀ a, f (Function.surjInv hf a) = a := Function.surjInv_eq hf
  refine ⟨f.ker, Fintype.ofFinite _,
    { toFun := fun x => (f x, ⟨x - Function.surjInv hf (f x), by
          rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩)
      invFun := fun p => Function.surjInv hf p.1 + p.2
      left_inv := fun x => by simp
      right_inv := fun p => by
        obtain ⟨a, r⟩ := p
        have h1 : f (Function.surjInv hf a + r) = a := by
          rw [map_add, hs, (AddMonoidHom.mem_ker).1 r.2, add_zero]
        refine Prod.ext h1 (Subtype.ext ?_)
        simp [h1] }, fun x => rfl⟩

end additive_combinatorics_sieve.Field.coord_map_quotient
