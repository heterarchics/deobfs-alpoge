module

public import Proofs.sieve_predicate_ops

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.sieve_convolution_identities

variable {σ : Type}

def crt_offset_from_X {Q : σ → ℕ} {P : σ ⊕ σ → ℕ} (B : ∀ i, ZMod (Q i)) (X : ∀ s, ZMod (P s)) : ∀ i, ZMod (Q i) :=
  fun i => B i + ((X (Sum.inr i)).val : ZMod (Q i))

def crt_add_offset {P : σ ⊕ σ → ℕ} {Q : σ → ℕ} (a : ∀ s, ZMod (P s)) (d : ∀ i, ZMod (Q i)) : ∀ s, ZMod (P s)
  | Sum.inl i => a (Sum.inl i)
  | Sum.inr i => a (Sum.inr i) + ((d i).val : ZMod _)

end spectral_character_approximation.main_sieve_estimate.sieve_convolution_identities
