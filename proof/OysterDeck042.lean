import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck042OKc6048 : Span terminate 6048 6072:=spanProof terminate 6048 24 (by decide +kernel)
theorem OysterDeck042OKc6072 : Span terminate 6072 6096:=spanProof terminate 6072 24 (by decide +kernel)
theorem OysterDeck042OKc6096 : Span terminate 6096 6120:=spanProof terminate 6096 24 (by decide +kernel)
theorem OysterDeck042OKc6120 : Span terminate 6120 6144:=spanProof terminate 6120 24 (by decide +kernel)
theorem OysterDeck042OKc6144 : Span terminate 6144 6168:=spanProof terminate 6144 24 (by decide +kernel)
theorem OysterDeck042OKc6168 : Span terminate 6168 6192:=spanProof terminate 6168 24 (by decide +kernel)
theorem OysterDeck042OK : Span terminate 6048 6192:=(spanJoin (spanJoin OysterDeck042OKc6048 (spanJoin OysterDeck042OKc6072 OysterDeck042OKc6096)) (spanJoin OysterDeck042OKc6120 (spanJoin OysterDeck042OKc6144 OysterDeck042OKc6168)))
end K3.Oyster
