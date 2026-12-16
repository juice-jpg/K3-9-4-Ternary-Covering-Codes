import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck021OKc3024 : Span terminate 3024 3048:=spanProof terminate 3024 24 (by decide +kernel)
theorem OysterDeck021OKc3048 : Span terminate 3048 3072:=spanProof terminate 3048 24 (by decide +kernel)
theorem OysterDeck021OKc3072 : Span terminate 3072 3096:=spanProof terminate 3072 24 (by decide +kernel)
theorem OysterDeck021OKc3096 : Span terminate 3096 3120:=spanProof terminate 3096 24 (by decide +kernel)
theorem OysterDeck021OKc3120 : Span terminate 3120 3144:=spanProof terminate 3120 24 (by decide +kernel)
theorem OysterDeck021OKc3144 : Span terminate 3144 3168:=spanProof terminate 3144 24 (by decide +kernel)
theorem OysterDeck021OK : Span terminate 3024 3168:=(spanJoin (spanJoin OysterDeck021OKc3024 (spanJoin OysterDeck021OKc3048 OysterDeck021OKc3072)) (spanJoin OysterDeck021OKc3096 (spanJoin OysterDeck021OKc3120 OysterDeck021OKc3144)))
end K3.Oyster
